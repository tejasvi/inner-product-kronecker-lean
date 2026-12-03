import EpRigidity.Proofs.V4.RampsDiag
import EpRigidity.Proofs.V4.RampsSparse
import EpRigidity.Proofs.V4.RampsFlat

/-!
# Theorems 7.54 and 7.55 and Remark 7.72 (ramp families)

Let the gate slopes lie in `⋃_{a ∈ A} a · {±1, …, ±K}`, where `A` (`|A| = r`) has generic offsets.
Take `Γ = (a⁻¹)_{a ∈ A}`, so the offsets of `Γ` are distinct. For a gate of slope `a j`, the
factor `D_{a⁻¹}E_{a⁻¹}` maps `T₀` to at most `8j² ≤ 8K²` nonzero entries (Lemma 7.68 with
`t = j`), and each of the other `r − 1` factors multiplies the support by at most `6`; so
`K₁ = 8K²6^{r−1}`. Each factor moves a diagonal by `0` or `±s`, so `K₂ = 3^r(⌊4L⌋ + 1)`
(Lemma 7.69). Proposition 7.71 with `ζ = c_W/2` and the activity bound `64(1 + 2F(c₀))/√p` of
Lemma 7.67 with Markov's inequality give the bound of Remark 7.72; Theorem 7.54 is the case
`K = 1`, Theorem 7.55 the case `A = {a₀}`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace EpRigidity

namespace TP

open Classical

variable {p : ℕ} [NeZero p]

/-! ## The steps `Γ = (a⁻¹)_{a ∈ A}` -/

/-- The list of inverses of the elements of `A`. -/
noncomputable def gamOf (A : Finset (ZMod p)) : List (ZMod p) :=
  List.ofFn fun t : Fin A.card => ((A.equivFin.symm t : A) : ZMod p)⁻¹

theorem gamOf_length (A : Finset (ZMod p)) : (gamOf A).length = A.card := List.length_ofFn

theorem mem_gamOf {A : Finset (ZMod p)} {a : ZMod p} (ha : a ∈ A) : a⁻¹ ∈ gamOf A :=
  List.mem_ofFn.mpr ⟨A.equivFin ⟨a, ha⟩, by simp⟩

theorem gamOf_ne_zero (hp : p.Prime) {A : Finset (ZMod p)} (hA : ∀ a ∈ A, a ≠ 0) :
    ∀ s ∈ gamOf A, s ≠ 0 := by
  haveI := Fact.mk hp
  intro s hs
  obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hs
  exact inv_ne_zero (hA _ (A.equivFin.symm t).2)

theorem gamOf_nodup (hp : p.Prime) {A : Finset (ZMod p)} : (gamOf A).Nodup := by
  haveI := Fact.mk hp
  refine List.nodup_ofFn.mpr fun t t' h => ?_
  have h1 : ((A.equivFin.symm t : A) : ZMod p) = ((A.equivFin.symm t' : A) : ZMod p) :=
    inv_injective h
  exact A.equivFin.symm.injective (Subtype.ext h1)

theorem gamOf_ne_nil {A : Finset (ZMod p)} (hA : 1 ≤ A.card) : gamOf A ≠ [] := by
  intro h
  have := gamOf_length A
  rw [h] at this
  simp at this
  omega

theorem gamOf_distinct {A : Finset (ZMod p)} (hG : GenericOffsets A) :
    DistinctOffsets (gamOf A) := by
  intro α β h
  simp only at h
  set e : Fin (gamOf A).length ≃ A := (finCongr (gamOf_length A)).trans A.equivFin.symm
  have hget : ∀ t, (gamOf A).get t = ((e t : A) : ZMod p)⁻¹ := by
    intro t
    exact List.get_ofFn (fun t : Fin A.card => ((A.equivFin.symm t : A) : ZMod p)⁻¹) t
  have key : ∀ γ : Fin (gamOf A).length → Fin 3,
      ∑ t, ((γ t : ℕ) : ZMod p) * (gamOf A).get t =
        ∑ a : A, (((γ (e.symm a)) : ℕ) : ZMod p) * (a : ZMod p)⁻¹ := by
    intro γ
    rw [← Equiv.sum_comp e]
    refine sum_congr rfl fun t _ => ?_
    rw [hget, Equiv.symm_apply_apply]
  rw [key, key] at h
  have := hG h
  funext t
  have := congrFun this (e t)
  simpa using this

/-! ## The constants `K₁` and `K₂` -/

theorem tnnz_T0_le (hp : p.Prime) (hp3 : 3 ≤ p) {A : Finset (ZMod p)} {a : ZMod p} (ha : a ∈ A)
    (ha0 : a ≠ 0) {j : ℤ} (hj1 : 1 ≤ |j|) {K : ℕ} (hjK : |j| ≤ K) (hK : 2 * K < p) (b : ZMod p)
    (L lam d : ℝ) :
    tnnz (phiOp (gamOf A) (bandT0 (R := ZMod 2) (a * (j : ZMod p)) b L lam d)) ≤
      8 * K ^ 2 * 6 ^ (A.card - 1) := by
  haveI := Fact.mk hp
  have hs := mem_gamOf ha
  rw [phiOp_erase hs]
  have hlen : ((gamOf A).erase a⁻¹).length = A.card - 1 := by
    rw [List.length_erase_of_mem hs, gamOf_length]
  have h1 := tnnz_phiOp_le ((gamOf A).erase a⁻¹)
    (opD a⁻¹ (opE a⁻¹ (bandT0 (R := ZMod 2) (a * (j : ZMod p)) b L lam d)))
  rw [hlen] at h1
  have hj0 : (j : ZMod p) ≠ 0 := by
    intro h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    have h2 := Int.le_of_dvd (by omega : 0 < |j|) ((dvd_abs (p : ℤ) j).mpr h0)
    omega
  have h2 := nc_lem_sparse_holds p hp hp3 (a * (j : ZMod p)) a⁻¹ b (d / lam + 2 * L)
    (mul_ne_zero ha0 hj0) (inv_ne_zero ha0) j (by field_simp) (by omega)
  have h3 : (tnnz (opD a⁻¹ (opE a⁻¹ (bandT0 (R := ZMod 2) (a * (j : ZMod p)) b L lam d))) : ℤ) ≤
      8 * K ^ 2 := by
    refine h2.trans ?_
    have : j ^ 2 ≤ (K : ℤ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg j) hjK 2
    linarith
  have h4 : tnnz (opD a⁻¹ (opE a⁻¹ (bandT0 (R := ZMod 2) (a * (j : ZMod p)) b L lam d))) ≤
      8 * K ^ 2 := by exact_mod_cast h3
  calc _ ≤ 6 ^ (A.card - 1) * tnnz (opD a⁻¹ (opE a⁻¹
        (bandT0 (R := ZMod 2) (a * (j : ZMod p)) b L lam d))) := h1
    _ ≤ 6 ^ (A.card - 1) * (8 * K ^ 2) := Nat.mul_le_mul_left _ h4
    _ = 8 * K ^ 2 * 6 ^ (A.card - 1) := by ring

theorem onDiag_P (hp : p.Prime) (Γ : List (ZMod p)) {a b : ZMod p} {L lam mu : ℝ}
    {η u : Fin p → ℝ} (ha : a ≠ 0) (hlam : 0 < lam) (hL : 0 ≤ L) (hη : ∀ i, |η i| ≤ L)
    (hu : ∀ i, u i = lam * (ramp a b i + η i) + mu) (d : ℝ) :
    OnDiagonals (phiOp Γ (bandP (R := ZMod 2) u a b L lam d)) (3 ^ Γ.length * (⌊4 * L⌋₊ + 1)) :=
  onDiagonals_phiOp Γ ((nc_lem_band_holds p hp a b L lam mu η u ha hlam hL hη hu).2.2.1 d)

/-! ## Markov's inequality for the number of active gates -/

theorem prXY_eq_sum {k : ℕ} (P : BVec k → BVec k → Prop) :
    prXY P = (∑ y : BVec k, prX (fun x => P x y)) / 2 ^ k := by
  unfold prXY prX
  rw [← sum_div, div_div, show (2 : ℝ) ^ k * 2 ^ k = 4 ^ k by rw [← mul_pow]; norm_num]
  congr 1
  rw [card_filter, Fintype.sum_prod_type, sum_comm]
  push_cast
  refine sum_congr rfl fun y _ => ?_
  rw [card_filter]
  push_cast
  rfl

theorem markov_active {N : ℕ} (g : Fin N → DirGate p) {τ : ℝ}
    (hact : ∀ l y, prX (fun x => ActiveNC (g l) x y) ≤ τ) (S : Set (BVec p × BVec p))
    {A₀ : ℝ} (hA₀ : 0 < A₀)
    (hS : ∀ x y, (x, y) ∈ S → A₀ ≤ ((univ.filter fun l => ActiveNC (g l) x y).card : ℝ)) :
    prXY (fun x y => (x, y) ∈ S) * A₀ ≤ N * τ := by
  have hsum : ∑ z : BVec p × BVec p, ((univ.filter fun l => ActiveNC (g l) z.1 z.2).card : ℝ) ≤
      N * τ * 4 ^ p := by
    have e : ∑ z : BVec p × BVec p, ((univ.filter fun l => ActiveNC (g l) z.1 z.2).card : ℝ) =
        ∑ l, ((univ.filter fun z : BVec p × BVec p => ActiveNC (g l) z.1 z.2).card : ℝ) := by
      simp only [card_filter]
      push_cast
      exact sum_comm
    rw [e]
    have hl : ∀ l, ((univ.filter fun z : BVec p × BVec p => ActiveNC (g l) z.1 z.2).card : ℝ) ≤
        τ * 4 ^ p := by
      intro l
      have h1 := prXY_eq_sum (fun x y => ActiveNC (g l) x y)
      unfold prXY at h1
      have h2 : (∑ y : BVec p, prX (fun x => ActiveNC (g l) x y)) ≤ τ * 2 ^ p := by
        calc _ ≤ ∑ _y : BVec p, τ := sum_le_sum fun y _ => hact l y
          _ = τ * 2 ^ p := by rw [sum_const, card_univ, card_bvec, nsmul_eq_mul]; push_cast; ring
      have h4 : (0 : ℝ) < 4 ^ p := by positivity
      have h2p : (0 : ℝ) < 2 ^ p := by positivity
      rw [div_eq_div_iff h4.ne' h2p.ne'] at h1
      have h44 : (4 : ℝ) ^ p = 2 ^ p * 2 ^ p := by rw [← mul_pow]; norm_num
      rw [h44] at h1 ⊢
      nlinarith
    calc _ ≤ ∑ _l : Fin N, τ * 4 ^ p := sum_le_sum fun l _ => hl l
      _ = N * τ * 4 ^ p := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  unfold prXY
  have h4 : (0 : ℝ) < 4 ^ p := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ h4]
  calc ((univ.filter fun z : BVec p × BVec p => (z.1, z.2) ∈ S).card : ℝ) * A₀ =
        ∑ _z ∈ univ.filter (fun z : BVec p × BVec p => (z.1, z.2) ∈ S), A₀ := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ z ∈ univ.filter (fun z : BVec p × BVec p => (z.1, z.2) ∈ S),
          ((univ.filter fun l => ActiveNC (g l) z.1 z.2).card : ℝ) :=
        sum_le_sum fun z hz => hS z.1 z.2 (mem_filter.mp hz).2
    _ ≤ ∑ z : BVec p × BVec p, ((univ.filter fun l => ActiveNC (g l) z.1 z.2).card : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ N * τ * 4 ^ p := hsum

/-! ## Estimates for the constants -/

theorem card_offsets_eq {Γ : List (ZMod p)} (hD : DistinctOffsets Γ) :
    (offsets Γ).card = 3 ^ Γ.length := by
  unfold offsets
  rw [card_image_of_injective _ hD]
  simp

theorem one_le_logb_p (hp3 : 3 ≤ p) : 1 ≤ Real.logb 2 p := by
  have hpr : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)

theorem logb_two_p_le (hp3 : 3 ≤ p) : Real.logb 2 (2 * p) ≤ 2 * Real.logb 2 p := by
  have hpr : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)]
  linarith [one_le_logb_p hp3]

theorem logb_NV_le {N : ℕ} (r : ℕ) (hp3 : 3 ≤ p) (hN : N ≤ p ^ 3) :
    Real.logb 2 (N * (3 ^ r * ((p : ℝ) + 2) + 1)) ≤ (5 + 2 * r) * Real.logb 2 p := by
  have hlp := one_le_logb_p hp3
  have hpr : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · simp only [h0, Nat.cast_zero, zero_mul, Real.logb_zero]
    positivity
  · have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hpos
    have hNp : (N : ℝ) ≤ (p : ℝ) ^ 3 := by exact_mod_cast hN
    have h3r : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    have hX : (N : ℝ) * (3 ^ r * ((p : ℝ) + 2) + 1) ≤ 2 * 3 ^ r * (p : ℝ) ^ 4 := by
      have h1 : 3 ^ r * ((p : ℝ) + 2) + 1 ≤ 2 * 3 ^ r * p := by nlinarith
      calc (N : ℝ) * (3 ^ r * ((p : ℝ) + 2) + 1) ≤ (p : ℝ) ^ 3 * (2 * 3 ^ r * p) :=
            mul_le_mul hNp h1 (by positivity) (by positivity)
        _ = 2 * 3 ^ r * (p : ℝ) ^ 4 := by ring
    have hlog3 : Real.logb 2 3 ≤ 2 := by
      have h4 : Real.logb 2 (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
        norm_num
      calc Real.logb 2 3 ≤ Real.logb 2 4 :=
            Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
        _ = 2 := h4
    calc Real.logb 2 (N * (3 ^ r * ((p : ℝ) + 2) + 1)) ≤ Real.logb 2 (2 * 3 ^ r * (p : ℝ) ^ 4) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hX
      _ = 1 + r * Real.logb 2 3 + 4 * Real.logb 2 p := by
          rw [Real.logb_mul (by positivity) (by positivity),
            Real.logb_mul (by norm_num) (by positivity), Real.logb_pow, Real.logb_pow,
            Real.logb_self_eq_one (by norm_num)]
          push_cast
          ring
      _ ≤ (5 + 2 * r) * Real.logb 2 p := by
          have : (r : ℝ) * Real.logb 2 3 ≤ 2 * r * Real.logb 2 p := by
            have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
            nlinarith
          nlinarith

theorem Br_le {N : ℕ} (r K : ℕ) {L : ℝ} (hL : 0 ≤ L) (hp3 : 3 ≤ p) (hN : N ≤ p ^ 3) :
    ((3 ^ r * (⌊4 * L⌋₊ + 1) : ℕ) : ℝ) * Real.logb 2 (N * (3 ^ r * ((p : ℝ) + 2) + 1)) +
      ((8 * K ^ 2 * 6 ^ (r - 1) : ℕ) : ℝ) * Real.logb 2 (2 * p) ≤
      (4 * 3 ^ r * (5 + 2 * r) + 16 * 6 ^ (r - 1)) * (L + K ^ 2 + 1) * Real.logb 2 p := by
  have hlp := one_le_logb_p hp3
  have h1 := logb_NV_le (N := N) r hp3 hN
  have h2 := logb_two_p_le hp3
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
  have hB : 8 * (K : ℝ) ^ 2 * 6 ^ (r - 1) * Real.logb 2 (2 * p) ≤
      16 * 6 ^ (r - 1) * K ^ 2 * Real.logb 2 p := by
    have : 0 ≤ 8 * (K : ℝ) ^ 2 * 6 ^ (r - 1) := by positivity
    nlinarith
  have hK0 : (0 : ℝ) ≤ K ^ 2 := by positivity
  have hpos1 : 0 ≤ (4 : ℝ) * 3 ^ r * (5 + 2 * r) := by positivity
  have hpos2 : 0 ≤ (16 : ℝ) * 6 ^ (r - 1) := by positivity
  nlinarith [mul_nonneg hpos1 (mul_nonneg hK0 (le_trans zero_le_one hlp)),
    mul_nonneg hpos2 (mul_nonneg (add_nonneg hL zero_le_one) (le_trans zero_le_one hlp))]

theorem prXY_le_one (P : BVec p → BVec p → Prop) : prXY P ≤ 1 := by
  unfold prXY
  rw [div_le_one (by positivity)]
  have h : ((Fintype.card (BVec p × BVec p) : ℕ) : ℝ) = (4 : ℝ) ^ p := by
    rw [Fintype.card_prod, card_bvec]
    push_cast
    rw [← mul_pow]
    norm_num
  calc _ ≤ ((Fintype.card (BVec p × BVec p) : ℕ) : ℝ) := by exact_mod_cast card_le_univ _
    _ = (4 : ℝ) ^ p := h

theorem cW1_le_one {q : ℕ} (W : Set (BVec p × BVec p)) : cW1 q W ≤ 1 := prXY_le_one _

theorem kap_pos (σ : ℕ) : 0 < kap σ := by
  rw [kap_eq, neg_pos]
  exact Real.logb_neg (by norm_num) (rhoS_pos σ) (rhoS_lt_one σ)

theorem rpow_two_point_five (hp : (0 : ℝ) < p) :
    (p : ℝ) ^ (2.5 : ℝ) = (p : ℝ) ^ 2 * Real.sqrt p := by
  rw [show (2.5 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add hp, Real.sqrt_eq_rpow]
  norm_cast

theorem prXY_le_add (P Q R : BVec p → BVec p → Prop) (h : ∀ x y, P x y → Q x y ∨ R x y) :
    prXY P ≤ prXY Q + prXY R := by
  unfold prXY
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub : (univ.filter fun z : BVec p × BVec p => P z.1 z.2) ⊆
      (univ.filter fun z : BVec p × BVec p => Q z.1 z.2) ∪
        (univ.filter fun z : BVec p × BVec p => R z.1 z.2) := by
    intro z hz
    rcases h z.1 z.2 (mem_filter.mp hz).2 with h' | h'
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h'⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h'⟩)
  exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)

/-! ## The core estimate -/

/-- The core of the proof of Remark 7.72: Proposition 7.71 with Markov's inequality. -/
theorem fspp_core (hM2 : nc_thm_M2) {c₀ : ℝ} (τ' : ℝ)
    (hflat : ∀ (a b : ZMod p) (L lam mu : ℝ) (η u : Fin p → ℝ), a ≠ 0 → 0 < lam →
      (∀ i, |η i| ≤ L) → L ≤ c₀ * p → (∀ i, u i = lam * (ramp a b i + η i) + mu) →
      ∀ (t : BVec p → ℝ) (y : BVec p), prX (fun x => ActiveNC ⟨u, t⟩ x y) ≤ τ')
    {q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hq : 3 ≤ q) {L : ℝ} (hL0 : 0 ≤ L)
    (hLc : L ≤ c₀ * p) {A : Finset (ZMod p)} {K : ℕ} (hr : 1 ≤ A.card) (hA0 : ∀ a ∈ A, a ≠ 0)
    (hG : GenericOffsets A) (hK1 : 1 ≤ K) (hK2 : 2 * K < p) {N : ℕ} (hN : N ≤ p ^ 3)
    (g : Fin N → DirGate p)
    (α : ZMod 2) (W : Set (BVec p × BVec p))
    (hg : ∀ l, ∃ a ∈ A, ∃ j : ℤ, 1 ≤ |j| ∧ |j| ≤ K ∧ CloseToSlope L (a * (j : ZMod p)) (g l).u)
    (hW : SwapClosed W) (hC : ∀ x y, (x, y) ∈ W → (parL g x y = α ↔ IPq q x y))
    (ζ : ℝ) (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hLo : 0 < kap A.card * ((4 : ℝ) ^ (-((3 : ℝ) ^ A.card)) / (4 * ((3 : ℝ) ^ A.card) ^ 2)) *
      (p : ℝ) ^ 2 - 3 * p * Real.logb 2 (2 * p) / ζ) :
    (cW1 q W - (ζ + 8 * ((3 : ℝ) ^ A.card) ^ 2 * 2 ^ (3 ^ A.card) / p)) *
      ((kap A.card * ((4 : ℝ) ^ (-((3 : ℝ) ^ A.card)) / (4 * ((3 : ℝ) ^ A.card) ^ 2)) *
        (p : ℝ) ^ 2 - 3 * p * Real.logb 2 (2 * p) / ζ) /
        ((4 * 3 ^ A.card * (5 + 2 * A.card) + 16 * 6 ^ (A.card - 1)) * (L + K ^ 2 + 1) *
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
  have hK : ∀ l (d : ℝ),
      tnnz (phiOp Γ (bandT0 (R := ZMod 2) (rep l).a (rep l).b L (rep l).lam d)) ≤ K₁ ∧
      OnDiagonals (phiOp Γ (bandP (R := ZMod 2) (g l).u (rep l).a (rep l).b L (rep l).lam d))
        K₂ := by
    intro l d
    refine ⟨tnnz_T0_le hp hp3 (ha l) (hA0 _ (ha l)) (hj1 l) (hjK l) hK2 (b l) L (lam l) d, ?_⟩
    have := onDiag_P hp Γ (hrep l).1 (hlam l) hL0 (hη l) (hu l) d
    rwa [hΓlen] at this
  obtain ⟨Bad, hBad, hineq⟩ := nc_prop_diag_of hM2 p q hp hq Γ hΓ (gamOf_nodup hp)
    (gamOf_ne_zero hp hA0) hD N g α L rep hrep K₁ K₂ hK₁ hK₂ hK W hW hC ζ hζ0 hζ1
  set Lo := kap r * ((4 : ℝ) ^ (-((3 : ℝ) ^ r)) / (4 * ((3 : ℝ) ^ r) ^ 2)) * (p : ℝ) ^ 2 -
    3 * p * Real.logb 2 (2 * p) / ζ with hLodef
  set Brmax := (4 * 3 ^ r * (5 + 2 * r) + 16 * 6 ^ (r - 1)) * (L + K ^ 2 + 1) *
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
    rw [hnO, hΓlen] at h1
    have hBr := Br_le (N := N) r K hL0 hp3 hN
    have hBr' : (K₂ : ℝ) * Real.logb 2 (N * (3 ^ r * ((p : ℝ) + 2) + 1)) +
        K₁ * Real.logb 2 (2 * p) ≤ Brmax := by
      simp only [K₂, K₁, Brmax]
      exact_mod_cast hBr
    have ha0 : (0 : ℝ) ≤ (univ.filter fun l => ActiveNC (g l) x y).card := Nat.cast_nonneg _
    rw [div_le_iff₀ hBrmax]
    have h1' : Lo ≤ ((univ.filter fun l => ActiveNC (g l) x y).card : ℝ) *
        (K₂ * Real.logb 2 (N * (3 ^ r * ((p : ℝ) + 2) + 1)) + K₁ * Real.logb 2 (2 * p)) := by
      simpa [Lo, kap] using h1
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

/-! ## Remark 7.72, Theorems 7.54 and 7.55 -/

theorem sqrt_le_self_nat (hp : 1 ≤ p) : Real.sqrt p ≤ p := by
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith

theorem theta_le {κc C' cW p lp l2p : ℝ} (hκc : 0 < κc) (hp : 0 < p) (hlp : 1 ≤ lp)
    (hl2p : l2p ≤ 2 * lp) (hC' : 24 / κc ≤ C') (hcW : C' * lp / p < cW) :
    3 * p * l2p / (cW / 2) ≤ κc * p ^ 2 / 2 := by
  have hcW0 : 0 < cW := lt_of_le_of_lt (by
    have : 0 ≤ C' := le_trans (by positivity) hC'
    positivity) hcW
  rw [div_le_iff₀ (by positivity)]
  have h1 : C' * lp < cW * p := by rwa [div_lt_iff₀ hp] at hcW
  have h2 : 24 / κc * lp ≤ C' * lp := mul_le_mul_of_nonneg_right hC' (by linarith)
  have h3 : 24 * lp ≤ κc * (cW * p) := by
    have h4 := h2.trans h1.le
    rw [div_mul_eq_mul_div, div_le_iff₀ hκc] at h4
    linarith
  have hl2p0 : 3 * p * l2p ≤ 6 * p * lp := by nlinarith
  nlinarith

theorem fspp_algebra {κc F Dr X L K p N : ℝ} (hκc : 0 < κc) (hF : 0 ≤ F) (hDr : 0 < Dr)
    (hp : 0 < p) (lp : ℝ) (hlp : 0 < lp) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hstep : (X / 2) * ((κc * p ^ 2 / 2) / (Dr * (L + K ^ 2 + 1) * lp)) ≤
      N * (64 * (1 + 2 * F) / Real.sqrt p)) :
    κc / (256 * (1 + 2 * F) * Dr) * X * (p ^ 2 * Real.sqrt p) / ((L + K ^ 2 + 1) * lp) ≤ N := by
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  have hk : 0 < Real.sqrt p / (64 * (1 + 2 * F)) := by positivity
  have hB : 0 < L + K ^ 2 + 1 := by positivity
  have heq1 : κc / (256 * (1 + 2 * F) * Dr) * X * (p ^ 2 * Real.sqrt p) / ((L + K ^ 2 + 1) * lp) =
      (X / 2) * ((κc * p ^ 2 / 2) / (Dr * (L + K ^ 2 + 1) * lp)) *
        (Real.sqrt p / (64 * (1 + 2 * F))) := by
    field_simp
    ring
  have heq2 : N * (64 * (1 + 2 * F) / Real.sqrt p) * (Real.sqrt p / (64 * (1 + 2 * F))) = N := by
    field_simp
  rw [heq1, ← heq2]
  exact mul_le_mul_of_nonneg_right hstep hk.le

theorem half_le_aux {C₁ C' cW p lp κc : ℝ} (hp : 0 < p) (hlp : 1 ≤ lp) (hC₁ : 0 < C₁)
    (hκc : 0 < κc) (hC' : C' = 24 / κc + 4 * C₁) :
    (cW - C' * lp / p) / 2 ≤ cW - (cW / 2 + C₁ / p) := by
  have h24 : 0 < 24 / κc := div_pos (by norm_num) hκc
  have h5 : 2 * C₁ ≤ C' * lp := by
    rw [hC']
    nlinarith
  have h6 : C₁ / p ≤ C' * lp / p / 2 := by
    rw [div_div, div_le_div_iff₀ hp (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h5 hp.le]
  linarith

theorem generic_singleton (hp : p.Prime) (hp3 : 3 ≤ p) {a₀ : ZMod p} (ha : a₀ ≠ 0) :
    GenericOffsets ({a₀} : Finset (ZMod p)) := by
  haveI := Fact.mk hp
  set x₀ : ({a₀} : Finset (ZMod p)) := ⟨a₀, mem_singleton_self _⟩
  have huniq : ∀ x : ({a₀} : Finset (ZMod p)), x = x₀ :=
    fun x => Subtype.ext (mem_singleton.mp x.2)
  have hsum : ∀ γ : ({a₀} : Finset (ZMod p)) → Fin 3,
      ∑ a : ({a₀} : Finset (ZMod p)), ((γ a : ℕ) : ZMod p) * (a : ZMod p)⁻¹ =
        ((γ x₀ : ℕ) : ZMod p) * a₀⁻¹ := by
    intro γ
    rw [Finset.sum_eq_single x₀ (fun x _ hx => absurd (huniq x) hx) (fun h => absurd
      (mem_univ x₀) h)]
  intro α β h
  simp only at h
  rw [hsum, hsum] at h
  have h1 : ((α x₀ : ℕ) : ZMod p) = ((β x₀ : ℕ) : ZMod p) :=
    mul_right_cancel₀ (inv_ne_zero ha) h
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  have hα := (α x₀).isLt
  have hβ := (β x₀).isLt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
  funext x
  rw [huniq x]
  exact Fin.ext h1

end TP

open TP Classical

/-- **Remark 7.72**, assuming the level-one identity (Theorem 7.63). -/
theorem nc_rem_FSpp_of (hM2 : nc_thm_M2) : nc_rem_FSpp := by
  intro r c₀ hr h0 h1
  obtain ⟨p₁, hflat⟩ := nc_lem_flat_act64 c₀ h0 h1
  obtain ⟨F, hFdef⟩ : ∃ F, F = flatF c₀ := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := hFdef ▸ flatF_nonneg h0 h1
  obtain ⟨κc, hκcdef⟩ : ∃ κc : ℝ, κc = kap r * ((4 : ℝ) ^ (-((3 : ℝ) ^ r)) /
      (4 * ((3 : ℝ) ^ r) ^ 2)) := ⟨_, rfl⟩
  have hκc0 : 0 < κc := by rw [hκcdef]; have := kap_pos r; positivity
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
    have := kap_le_one r
    have := kap_nonneg r
    nlinarith
  obtain ⟨C₁, hC₁def⟩ : ∃ C₁ : ℝ, C₁ = 8 * ((3 : ℝ) ^ r) ^ 2 * 2 ^ (3 ^ r) := ⟨_, rfl⟩
  have hC₁ : 0 < C₁ := by rw [hC₁def]; positivity
  obtain ⟨Dr, hDrdef⟩ : ∃ Dr : ℝ, Dr = 4 * 3 ^ r * (5 + 2 * r) + 16 * 6 ^ (r - 1) := ⟨_, rfl⟩
  have hDr : 1 ≤ Dr := by
    have : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    have : (0 : ℝ) ≤ 16 * 6 ^ (r - 1) := by positivity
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
  intro p q hp hp₀ hq L hL0 hLc A K hAr hA0 hG hK1 hK2 N g α W hg hW hC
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
  have core := fspp_core hM2 (c₀ := c₀) (64 * (1 + 2 * F) / Real.sqrt p)
    (fun a b L lam mu η u ha hlam hη hLc hu t y => by
      rw [hFdef]
      exact (hflat p hp hp₁ a b L lam mu η u ha hlam hη hLc hu).2.2.2 t y)
    hp hp3 hq hL0 hLc (by omega : 1 ≤ A.card) hA0 hG hK1 hK2 hN g α W hg hW hC ζ hζ0 hζ1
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

/-- **Theorem 7.54**, assuming the level-one identity (Theorem 7.63): the case `K = 1`. -/
theorem nc_thm_FS_of (hM2 : nc_thm_M2) : nc_thm_FS := by
  intro s c₀ hs h0 h1
  obtain ⟨c, C', p₀, hc, hC', h⟩ := nc_rem_FSpp_of hM2 s c₀ hs h0 h1
  refine ⟨c / 2, C', max p₀ 3, by positivity, hC', ?_⟩
  intro p q hp hp₀ hq L hL0 hLc S hSc hS0 hG N g α W hg hW hC
  have hp3 : 3 ≤ p := le_of_max_le_right hp₀
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hmain := h p q hp (le_of_max_le_left hp₀) hq L hL0 hLc S 1 hSc hS0 hG le_rfl (by omega)
    N g α W (fun l => by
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

/-- **Theorem 7.55**, assuming the level-one identity (Theorem 7.63): the case `A = {a₀}`. -/
theorem nc_thm_FSp_of (hM2 : nc_thm_M2) : nc_thm_FSp := by
  intro c₀ h0 h1
  obtain ⟨c, C', p₀, hc, hC', h⟩ := nc_rem_FSpp_of hM2 1 c₀ le_rfl h0 h1
  refine ⟨c, C', max p₀ 3, hc, hC', ?_⟩
  intro p q hp hp₀ hq L hL0 hLc a₀ K ha₀ hK1 hK2 N g α W hg hW hC
  have hp3 : 3 ≤ p := le_of_max_le_right hp₀
  haveI : NeZero p := ⟨hp.ne_zero⟩
  exact h p q hp (le_of_max_le_left hp₀) hq L hL0 hLc {a₀} K (card_singleton a₀)
    (fun a ha => by rw [mem_singleton.mp ha]; exact ha₀) (generic_singleton hp hp3 ha₀) hK1 hK2
    N g α W (fun l => by
      obtain ⟨j, hj1, hjK, hcl⟩ := hg l
      exact ⟨a₀, mem_singleton_self _, j, hj1, hjK, hcl⟩) hW hC


end EpRigidity
