import EpRigidity.Statements.S3Mw
import EpRigidity.Proofs.V4.Chatterjee

/-!
# Concentration for matching statistics (Lemma 3.35)

For `a ≤ b` a uniformly random maximum matching between sets of sizes `a` and `b` is a uniformly
random injection `σ : Fin a ↪ Fin b`.  For `R ⊆ Fin a × Fin b` let `X(σ) = #{i : (i, σ i) ∈ R}`,
and write `χ i y = [(i, y) ∈ R]`.  Composing `σ` with the transposition `(j k)` of `Fin b`, for
`(j, k)` uniform, gives an exchangeable pair.  Since
`χ i ((j k) y) − χ i y = [y = j](χ i k − χ i y) + [y = k](χ i j − χ i y)`,
* `∑_{j,k} (X(σ) − X((j k)σ)) = 2b (X(σ) − |R|/b)`, and
* `∑_{j,k} (X(σ) − X((j k)σ))² ≤ 4b X(σ) + 4|R|`
  (only the at most two `i` with `σ i ∈ {j, k}` contribute, each by at most `1`).

Chatterjee's inequality with `λ = 2b`, `B = 1` and `C = 2|R|/b` gives `E X = |R|/b` and, for
`t = δ E X`, `Pr[|X − E X| ≥ δ E X] ≤ 2 exp(−δ² E X/(4 + 2δ))`.
-/

open Finset

namespace EpRigidity

namespace MwConc

variable {a b : ℕ}

/-- `σ` followed by the transposition `(j k)`. -/
def swapEmb (j k : Fin b) (σ : Fin a ↪ Fin b) : Fin a ↪ Fin b :=
  σ.trans (Equiv.swap j k).toEmbedding

theorem swapEmb_apply (j k : Fin b) (σ : Fin a ↪ Fin b) (i : Fin a) :
    swapEmb j k σ i = Equiv.swap j k (σ i) := rfl

theorem swapEmb_involutive (κ : Fin b × Fin b) :
    Function.Involutive (fun σ : Fin a ↪ Fin b => swapEmb κ.1 κ.2 σ) := by
  intro σ
  ext i
  simp [swapEmb_apply]

/-- `χ i y = [(i, y) ∈ R]`. -/
def chi (R : Finset (Fin a × Fin b)) (i : Fin a) (y : Fin b) : ℝ := if (i, y) ∈ R then 1 else 0

theorem chi_nonneg (R : Finset (Fin a × Fin b)) (i : Fin a) (y : Fin b) : 0 ≤ chi R i y := by
  unfold chi; split_ifs <;> norm_num

theorem chi_le_one (R : Finset (Fin a × Fin b)) (i : Fin a) (y : Fin b) : chi R i y ≤ 1 := by
  unfold chi; split_ifs <;> norm_num

/-- `X(σ) = ∑_i χ i (σ i)`. -/
def Xr (R : Finset (Fin a × Fin b)) (σ : Fin a ↪ Fin b) : ℝ := ∑ i, chi R i (σ i)

/-- The centred statistic `X(σ) − |R|/b`. -/
noncomputable def fX (R : Finset (Fin a × Fin b)) (σ : Fin a ↪ Fin b) : ℝ :=
  Xr R σ - R.card / b

theorem Xr_eq (R : Finset (Fin a × Fin b)) (σ : Fin a ↪ Fin b) :
    Xr R σ = ((univ.filter fun i => (i, σ i) ∈ R).card : ℝ) := by
  unfold Xr chi
  rw [Finset.sum_boole]

theorem sum_row (R : Finset (Fin a × Fin b)) : ∑ i, ∑ y, chi R i y = R.card := by
  rw [← Fintype.sum_prod_type' (fun i y => chi R i y)]
  simp only [chi, Prod.mk.eta]
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem chi_swap (R : Finset (Fin a × Fin b)) (i : Fin a) (j k y : Fin b) :
    chi R i (Equiv.swap j k y) - chi R i y =
      (if y = j then chi R i k - chi R i y else 0) +
        (if y = k then chi R i j - chi R i y else 0) := by
  rcases eq_or_ne y j with rfl | h1
  · rcases eq_or_ne y k with rfl | h2
    · simp
    · simp [Equiv.swap_apply_left, h2]
  · rcases eq_or_ne y k with rfl | h2
    · simp [Equiv.swap_apply_right, h1]
    · simp [Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]

theorem sum_ite_fst (y : Fin b) (g : Fin b → ℝ) :
    ∑ κ : Fin b × Fin b, (if y = κ.1 then g κ.2 else 0) = ∑ z, g z := by
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_ite_eq]
  simp

theorem sum_ite_snd (y : Fin b) (g : Fin b → ℝ) :
    ∑ κ : Fin b × Fin b, (if y = κ.2 then g κ.1 else 0) = ∑ z, g z := by
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_ite_eq]
  simp

theorem sum_chi_swap (R : Finset (Fin a × Fin b)) (i : Fin a) (y : Fin b) :
    ∑ κ : Fin b × Fin b, (chi R i y - chi R i (Equiv.swap κ.1 κ.2 y)) =
      2 * (b * chi R i y - ∑ z, chi R i z) := by
  have h : ∀ κ : Fin b × Fin b, chi R i y - chi R i (Equiv.swap κ.1 κ.2 y) =
      -((if y = κ.1 then chi R i κ.2 - chi R i y else 0) +
        (if y = κ.2 then chi R i κ.1 - chi R i y else 0)) := by
    intro κ
    rw [← chi_swap]
    ring
  rw [Finset.sum_congr rfl (fun κ _ => h κ), Finset.sum_neg_distrib, Finset.sum_add_distrib,
    sum_ite_fst y (fun z => chi R i z - chi R i y), sum_ite_snd y (fun z => chi R i z - chi R i y),
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The linear regression identity, with `λ = 2b`. -/
theorem hmean (R : Finset (Fin a × Fin b)) (hb : 0 < b) (σ : Fin a ↪ Fin b) :
    ∑ κ : Fin b × Fin b, (fX R σ - fX R (swapEmb κ.1 κ.2 σ)) = (2 * b) * fX R σ := by
  have e : ∀ κ : Fin b × Fin b, fX R σ - fX R (swapEmb κ.1 κ.2 σ) =
      ∑ i, (chi R i (σ i) - chi R i (Equiv.swap κ.1 κ.2 (σ i))) := by
    intro κ
    simp only [fX, Xr, swapEmb_apply, Finset.sum_sub_distrib]
    ring
  rw [Finset.sum_congr rfl (fun κ _ => e κ), Finset.sum_comm]
  simp_rw [sum_chi_swap]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_row]
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  simp only [fX, Xr]
  field_simp

/-- The variance bound `∑_{j,k} (X(σ) − X((j k)σ))² ≤ 4b X(σ) + 4|R|`. -/
theorem hvar (R : Finset (Fin a × Fin b)) (hb : 0 < b) (σ : Fin a ↪ Fin b) :
    ∑ κ : Fin b × Fin b, (fX R σ - fX R (swapEmb κ.1 κ.2 σ)) ^ 2 ≤
      2 * (2 * b) * (1 * fX R σ + 2 * (R.card / b)) := by
  classical
  set S1 : Fin b × Fin b → ℝ := fun κ => ∑ i,
    ((if σ i = κ.1 then |chi R i κ.2 - chi R i (σ i)| else 0) +
      (if σ i = κ.2 then |chi R i κ.1 - chi R i (σ i)| else 0)) with hS1
  set S2 : Fin b × Fin b → ℝ := fun κ => ∑ i,
    ((if σ i = κ.1 then chi R i κ.2 + chi R i (σ i) else 0) +
      (if σ i = κ.2 then chi R i κ.1 + chi R i (σ i) else 0)) with hS2
  -- `|D| ≤ S1`
  have hD : ∀ κ : Fin b × Fin b, |fX R σ - fX R (swapEmb κ.1 κ.2 σ)| ≤ S1 κ := by
    intro κ
    have e : fX R σ - fX R (swapEmb κ.1 κ.2 σ) = -∑ i,
        ((if σ i = κ.1 then chi R i κ.2 - chi R i (σ i) else 0) +
          (if σ i = κ.2 then chi R i κ.1 - chi R i (σ i) else 0)) := by
      simp only [fX, Xr, swapEmb_apply]
      rw [← Finset.sum_neg_distrib]
      have : ∀ i, -((if σ i = κ.1 then chi R i κ.2 - chi R i (σ i) else 0) +
          (if σ i = κ.2 then chi R i κ.1 - chi R i (σ i) else 0)) =
          chi R i (σ i) - chi R i (Equiv.swap κ.1 κ.2 (σ i)) := by
        intro i; rw [← chi_swap]; ring
      simp_rw [this, Finset.sum_sub_distrib]
      ring
    rw [e, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (abs_add_le _ _).trans ?_
    gcongr <;> split_ifs <;> simp
  -- `S1 ≤ 2`
  have hcount : ∀ z : Fin b, ∑ i, (if σ i = z then (1 : ℝ) else 0) ≤ 1 := by
    intro z
    rw [Finset.sum_boole]
    have : (univ.filter fun i => σ i = z).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun i hi i' hi' => σ.injective ?_
      rw [(mem_filter.mp hi).2, (mem_filter.mp hi').2]
    exact_mod_cast this
  have habs1 : ∀ i (y z : Fin b), |chi R i z - chi R i y| ≤ 1 := by
    intro i y z
    rw [abs_sub_le_iff]
    constructor <;> linarith [chi_nonneg R i y, chi_nonneg R i z, chi_le_one R i y,
      chi_le_one R i z]
  have hS1le : ∀ κ, S1 κ ≤ 2 := by
    intro κ
    have h1 : S1 κ ≤ ∑ i, ((if σ i = κ.1 then (1 : ℝ) else 0) + (if σ i = κ.2 then 1 else 0)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      gcongr <;> split_ifs <;> simp [habs1]
    rw [Finset.sum_add_distrib] at h1
    linarith [hcount κ.1, hcount κ.2]
  have hS1nn : ∀ κ, 0 ≤ S1 κ := fun κ => (abs_nonneg _).trans (hD κ)
  -- `S1 ≤ S2`
  have hS12 : ∀ κ, S1 κ ≤ S2 κ := by
    intro κ
    refine Finset.sum_le_sum fun i _ => ?_
    have h : ∀ y z : Fin b, |chi R i z - chi R i y| ≤ chi R i z + chi R i y := by
      intro y z
      rw [abs_sub_le_iff]
      constructor <;> linarith [chi_nonneg R i y, chi_nonneg R i z]
    gcongr <;> split_ifs <;> simp [h]
  -- `D² ≤ 2 S2`
  have hD2 : ∀ κ, (fX R σ - fX R (swapEmb κ.1 κ.2 σ)) ^ 2 ≤ 2 * S2 κ := by
    intro κ
    have h1 := hD κ
    have h2 := hS1le κ
    have h3 := hS12 κ
    have h4 := hS1nn κ
    have h5 : (fX R σ - fX R (swapEmb κ.1 κ.2 σ)) ^ 2 ≤ S1 κ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith
  -- `∑ S2 = 2|R| + 2b X`
  have hsumS2 : ∑ κ, S2 κ = 2 * R.card + 2 * b * Xr R σ := by
    simp only [hS2]
    rw [Finset.sum_comm]
    have e : ∀ i, ∑ κ : Fin b × Fin b,
        ((if σ i = κ.1 then chi R i κ.2 + chi R i (σ i) else 0) +
          (if σ i = κ.2 then chi R i κ.1 + chi R i (σ i) else 0)) =
        2 * (∑ z, chi R i z + b * chi R i (σ i)) := by
      intro i
      rw [Finset.sum_add_distrib, sum_ite_fst (σ i) (fun z => chi R i z + chi R i (σ i)),
        sum_ite_snd (σ i) (fun z => chi R i z + chi R i (σ i)), Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [Finset.sum_congr rfl (fun i _ => e i), ← Finset.mul_sum, Finset.sum_add_distrib, sum_row,
      ← Finset.mul_sum]
    simp only [Xr]
    ring
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  calc ∑ κ : Fin b × Fin b, (fX R σ - fX R (swapEmb κ.1 κ.2 σ)) ^ 2
      ≤ ∑ κ, 2 * S2 κ := Finset.sum_le_sum fun κ _ => hD2 κ
    _ = 2 * (2 * R.card + 2 * b * Xr R σ) := by rw [← Finset.mul_sum, hsumS2]
    _ = 2 * (2 * b) * (1 * fX R σ + 2 * (R.card / b)) := by
        simp only [fX]
        field_simp
        ring

end MwConc

open MwConc

/-- **Lemma 3.35** (concentration for permutation statistics). -/
theorem Mw_lem_conc_holds : Mw_lem_conc := by
  intro a b hab hb R X EX
  have hb0 : 0 < b := hb
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb0
  have hXr : ∀ σ, (X σ : ℝ) = Xr R σ := fun σ => (Xr_eq R σ).symm
  have hΩ : 0 < Fintype.card (Fin a ↪ Fin b) := Fintype.card_pos_iff.mpr ⟨Fin.castLEEmb hab⟩
  have hΩR : (0 : ℝ) < Fintype.card (Fin a ↪ Fin b) := by exact_mod_cast hΩ
  have hl : (0 : ℝ) < 2 * b := by linarith
  have hsum : ∑ σ : Fin a ↪ Fin b, fX R σ = 0 :=
    Chatterjee.sum_eq_zero_of_mean (K := Fin b × Fin b) (fun κ σ => swapEmb κ.1 κ.2 σ)
      swapEmb_involutive (fX R) (2 * b) hl (hmean R hb0)
  have hEX : EX = R.card / b := by
    show (∑ σ, (X σ : ℝ)) / _ = _
    have e : ∑ σ : Fin a ↪ Fin b, (X σ : ℝ) =
        ∑ σ : Fin a ↪ Fin b, (fX R σ + R.card / b) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [hXr]
      simp only [fX]
      ring
    rw [e, Finset.sum_add_distrib, hsum, zero_add, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp
  refine ⟨hEX, fun δ hδ hδ1 => ?_⟩
  have hfilt : (univ.filter fun σ : Fin a ↪ Fin b => δ * EX ≤ |(X σ : ℝ) - EX|) =
      univ.filter fun σ => δ * (R.card / b) ≤ |fX R σ| := by
    refine Finset.filter_congr fun σ _ => ?_
    rw [hXr, hEX]
    rfl
  rw [hfilt, hEX]
  rcases Nat.eq_zero_or_pos R.card with h0 | hpos
  · -- `R = ∅`: the bound is trivial
    rw [h0]
    simp only [Nat.cast_zero, zero_div, mul_zero, neg_zero, Real.exp_zero, mul_one]
    rw [div_le_iff₀ hΩR]
    have := card_le_univ (univ.filter fun σ : Fin a ↪ Fin b => (0 : ℝ) ≤ |fX R σ|)
    have h' : ((univ.filter fun σ : Fin a ↪ Fin b => (0 : ℝ) ≤ |fX R σ|).card : ℝ) ≤
        Fintype.card (Fin a ↪ Fin b) := by exact_mod_cast this
    linarith
  · set μ : ℝ := R.card / b with hμ
    have hμpos : 0 < μ := by
      rw [hμ]
      exact div_pos (by exact_mod_cast hpos) hbR
    have hC : (0 : ℝ) < 2 * μ := by linarith
    have ht : (0 : ℝ) ≤ δ * μ := by positivity
    have hmain := Chatterjee.chatterjee_tail (K := Fin b × Fin b) (fun κ σ => swapEmb κ.1 κ.2 σ)
      swapEmb_involutive (fX R) (2 * b) 1 (2 * μ) hl (hmean R hb0) (hvar R hb0) zero_le_one hC
      (δ * μ) ht
    rw [div_le_iff₀ hΩR]
    have e : (δ * μ) ^ 2 / (2 * (2 * μ + 1 * (δ * μ))) = δ ^ 2 * μ / (4 + 2 * δ) := by
      field_simp
      ring
    rw [e] at hmain
    linarith

end EpRigidity
