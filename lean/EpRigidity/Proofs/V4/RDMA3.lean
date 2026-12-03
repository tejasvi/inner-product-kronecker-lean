import EpRigidity.Proofs.V4.RDMA1
import EpRigidity.Proofs.V4.RDMA2

/-!
# Lemma 7.91: averaging over the assignments (bound (a) for a fixed target)

Condition on the gates outside `A₀` and on the multisets of the column values of the gates of `A₀` (distinct
values), and fix targets `w` for the rows. By `per_sigmaG`, Minkowski's inequality in `L^{n'}` over the
uniform assignment `σ` and the independence of the bijections `σ_l`, the conditional probability that every
row of `∑_{l∈A₀} U_l` equals its target is at most `(2^{−n} ∑_{Z⊆x} ∏_{l∈A₀} M_l(Z))^{n'}` with
`M_l(Z) = (𝔼_τ |φ_l(Z; τ)|^{n'})^{1/n'} ≤ 1`. For `|Z| ∈ [δn, (1−δ)n]`, `φ_l(Z; τ)` is `φ` at the uniform
`|Z|`-subset `ρ(τ(Z))` of `[n]`, so `M_l(Z) ≤ ϱ = exp(−δ²/(130C₀ ln n))` for typical pairs (`s5_coll`); the other
`Z` are at most `2 · 2^{H(δ)n}`. Hence the bound `(2^{1−(1−H(δ))n} + ϱ^b)^{n'}` (`maG_core`).
-/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace EpRigidity

namespace RDMA

open RDGauss RandFourier RandPerm RandMa2 RandEntropy RandS5 Classical

variable {k N : ℕ}

/-- The conclusion of `s5_coll` for a threshold `n₀`. -/
def CollOK (δ : ℝ) (n₀ : ℕ) : Prop :=
  ∀ (n n' s : ℕ) (ν : ℕ → ℝ), n₀ ≤ n → (∀ c, 0 ≤ ν c) → ∑ c ∈ range (n + 1), ν c = 1 →
    ∑ c ∈ range (n + 1), ν c ^ 2 ≤ C0RD * Real.log n / n →
    δ * n ≤ s → (s : ℝ) ≤ (1 - δ) * n → (n : ℝ) / 2 ≤ n' → (n' : ℝ) ≤ 2 * n →
    ((∑ Z ∈ (range n).powersetCard s, |phiS5 n ν Z| ^ n') / (n.choose s : ℝ)) ^ (1 / (n' : ℝ)) ≤
      Real.exp (-(δ ^ 2 / (130 * C0RD * Real.log n)))

theorem collOK_exists (δ : ℝ) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) : ∃ n₀ : ℕ, CollOK δ n₀ :=
  s5_coll δ hδ hδ4

/-- The middle bound of one gate. -/
theorem mid_bound {δ : ℝ} {n₀ : ℕ} (hn₀ : CollOK δ n₀) {x : BVec k} {V : Fin N × Fin k → ℝ}
    {d : Fin N → ℝ} {l : Fin N} (hinj : Set.InjOn (gdir V l) (colSet x))
    (htyp : TypicalPair (gdir V l) x (d l)) (hn : n₀ ≤ (colSet x).card) {q : ℕ}
    (hq1 : ((colSet x).card : ℝ) / 2 ≤ q) (hq2 : (q : ℝ) ≤ 2 * (colSet x).card)
    {Z : Finset (Fin k)} (hZ : Z ⊆ colSet x) (hZ1 : δ * (colSet x).card ≤ Z.card)
    (hZ2 : (Z.card : ℝ) ≤ (1 - δ) * (colSet x).card) :
    ((∑ τ : PermOn (colSet x), |phiG (colSet x) V d l τ Z| ^ q) /
        Fintype.card (PermOn (colSet x))) ^ (1 / (q : ℝ)) ≤
      Real.exp (-(δ ^ 2 / (130 * C0RD * Real.log (colSet x).card))) := by
  set P := colSet x
  set v := gdir V l
  set μ := muPref v x (d l)
  have havg : (∑ τ : PermOn P, |phiG P V d l τ Z| ^ q) / Fintype.card (PermOn P) =
      (∑ Z' ∈ (range P.card).powersetCard Z.card, |phiS5 P.card μ Z'| ^ q) /
        (P.card.choose Z.card) := by
    have h1 : ∀ τ : PermOn P, |phiG P V d l τ Z| ^ q =
        (fun T => |phiS5 P.card μ (T.image (rankU v P))| ^ q) (Z.image τ.1) := by
      intro τ
      rw [phiG_prefix hinj τ hZ]
    simp_rw [h1]
    have h2 := avg_permOn_image P Z hZ (fun T => |phiS5 P.card μ (T.image (rankU v P))| ^ q)
    have h3 := sum_image_rank hinj Z.card (fun Z' => |phiS5 P.card μ Z'| ^ q)
    rw [h2, h3]
  rw [havg]
  exact hn₀ P.card q Z.card μ hn (muPref_nonneg v x (d l)) (sum_muPref v x (d l)) htyp hZ1 hZ2
    hq1 hq2

/-- Bound (a) for fixed row targets. -/
theorem maG_core {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) {n₀ : ℕ} (hn₀ : CollOK δ n₀)
    (x : BVec k) (A₀ : Finset (Fin N)) (d : Fin N → ℝ) (w : Fin k → Fin k → ZMod 2)
    (V : Fin N × Fin k → ℝ) (hn : n₀ ≤ (colSet x).card) (h2n : 2 ≤ (colSet x).card)
    (hq1 : ((colSet x).card : ℝ) / 2 ≤ (colSet x)ᶜ.card)
    (hq2 : ((colSet x)ᶜ.card : ℝ) ≤ 2 * (colSet x).card)
    (hinj : ∀ l ∈ A₀, Set.InjOn (gdir V l) (colSet x))
    (htyp : ∀ l ∈ A₀, TypicalPair (gdir V l) x (d l)) :
    condProbG A₀ (colSet x) V (coreG A₀ (colSet x) d w) ≤
      ((2 : ℝ) ^ (1 - (1 - entropy2 δ) * (colSet x).card) +
        Real.exp (-(δ ^ 2 / (130 * C0RD * Real.log (colSet x).card))) ^ A₀.card) ^
          (colSet x)ᶜ.card := by
  set P := colSet x with hP
  set n := P.card with hn_def
  set q := Pᶜ.card with hq
  have hq1' : 1 ≤ q := by
    have : (1 : ℝ) ≤ q := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast h2n
      linarith
    exact_mod_cast this
  set F : Finset (Fin k) → (Fin N → PermOn P) → ℝ :=
    fun Z σ => (∏ l ∈ A₀, |phiG P V d l (σ l) Z|) / 2 ^ n with hFdef
  have hF0 : ∀ Z σ, 0 ≤ F Z σ := fun Z σ => by positivity
  set m : Fin N → Finset (Fin k) → ℝ := fun l Z =>
    (∑ τ : PermOn P, |phiG P V d l τ Z| ^ q) / Fintype.card (PermOn P)
  have hm0 : ∀ l Z, 0 ≤ m l Z := fun l Z => by positivity
  have hm1 : ∀ l Z, m l Z ≤ 1 := by
    intro l Z
    have hK : (0 : ℝ) < Fintype.card (PermOn P) := by exact_mod_cast Fintype.card_pos
    rw [div_le_one hK]
    calc ∑ τ : PermOn P, |phiG P V d l τ Z| ^ q ≤ ∑ _τ : PermOn P, (1 : ℝ) :=
          sum_le_sum fun τ _ => pow_le_one₀ (abs_nonneg _) (abs_phiG_le P V d l τ Z)
      _ = Fintype.card (PermOn P) := by simp
  set b : Fin N → Finset (Fin k) → ℝ := fun l Z => m l Z ^ (1 / (q : ℝ))
  have hb0 : ∀ l Z, 0 ≤ b l Z := fun l Z => Real.rpow_nonneg (hm0 l Z) _
  have hb1 : ∀ l Z, b l Z ≤ 1 := fun l Z => Real.rpow_le_one (hm0 l Z) (hm1 l Z) (by positivity)
  -- step 1: a fixed assignment
  have h1 : condProbG A₀ P V (coreG A₀ P d w) ≤
      (∑ σ, (∑ Z ∈ P.powerset, F Z σ) ^ q) / Fintype.card (Fin N → PermOn P) := by
    unfold condProbG
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine sum_le_sum fun σ _ => ?_
    have := per_sigmaG A₀ P d w V σ
    rw [sum_div] at this
    exact this
  -- step 2: Minkowski
  have h2 := minkowski_avg P.powerset F hF0 q hq1'
  -- step 3: the inner terms
  have h3 : ∀ Z, ((∑ σ, F Z σ ^ q) / Fintype.card (Fin N → PermOn P)) ^ (1 / (q : ℝ)) =
      (∏ l ∈ A₀, b l Z) / 2 ^ n := by
    intro Z
    have e1 : ∀ σ : Fin N → PermOn P, F Z σ ^ q =
        (∏ l ∈ A₀, |phiG P V d l (σ l) Z| ^ q) / (2 ^ n) ^ q := by
      intro σ
      rw [hFdef, div_pow, prod_pow]
    simp_rw [e1]
    rw [← sum_div, div_right_comm, avg_prod A₀ (fun l τ => |phiG P V d l τ Z| ^ q)]
    have hpos : (0 : ℝ) < (2 ^ n) ^ q := by positivity
    rw [Real.div_rpow (prod_nonneg fun l _ => hm0 l Z) hpos.le,
      ← Real.finsetProd_rpow _ _ (fun l _ => hm0 l Z)]
    congr 1
    rw [one_div, Real.pow_rpow_inv_natCast (by positivity) (by omega)]
  -- step 4: the sum over `Z`
  set a : ℝ := (2 : ℝ) ^ (1 - (1 - entropy2 δ) * n)
  set ϱ : ℝ := Real.exp (-(δ ^ 2 / (130 * C0RD * Real.log n)))
  set e : ℝ := ϱ ^ A₀.card
  have hMid : ∀ Z ∈ P.powerset, δ * n ≤ Z.card → (Z.card : ℝ) ≤ (1 - δ) * n →
      ∏ l ∈ A₀, b l Z ≤ e := by
    intro Z hZ hZ1 hZ2
    have hZP := mem_powerset.mp hZ
    calc ∏ l ∈ A₀, b l Z ≤ ∏ _l ∈ A₀, ϱ :=
          prod_le_prod₀ (fun l _ => hb0 l Z) fun l hl =>
            mid_bound hn₀ (hinj l hl) (htyp l hl) hn hq1 hq2 hZP hZ1 hZ2
      _ = e := prod_const ϱ
  have h4 : ∑ Z ∈ P.powerset, (∏ l ∈ A₀, b l Z) / 2 ^ n ≤ a + e := by
    set Mid : Finset (Fin k) → Prop := fun Z => δ * n ≤ Z.card ∧ (Z.card : ℝ) ≤ (1 - δ) * n
    rw [← sum_filter_add_sum_filter_not P.powerset Mid]
    have h2n' : (0 : ℝ) < 2 ^ n := by positivity
    have he0 : 0 ≤ e := pow_nonneg (Real.exp_pos _).le _
    have hpart1 : ∑ Z ∈ P.powerset.filter Mid, (∏ l ∈ A₀, b l Z) / 2 ^ n ≤ e := by
      calc ∑ Z ∈ P.powerset.filter Mid, (∏ l ∈ A₀, b l Z) / 2 ^ n
          ≤ ∑ _Z ∈ P.powerset.filter Mid, e / 2 ^ n := by
            refine sum_le_sum fun Z hZ => ?_
            have hZ' := mem_filter.mp hZ
            exact div_le_div_of_nonneg_right (hMid Z hZ'.1 hZ'.2.1 hZ'.2.2) h2n'.le
        _ = (P.powerset.filter Mid).card * (e / 2 ^ n) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ 2 ^ n * (e / 2 ^ n) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have := card_le_card (filter_subset Mid P.powerset)
            rw [card_powerset] at this
            exact_mod_cast this
        _ = e := by field_simp
    have hpart2 : ∑ Z ∈ P.powerset.filter (fun Z => ¬ Mid Z), (∏ l ∈ A₀, b l Z) / 2 ^ n ≤ a := by
      have hsub : P.powerset.filter (fun Z => ¬ Mid Z) ⊆
          P.powerset.filter (fun Z => (Z.card : ℝ) < δ * n) ∪
            P.powerset.filter (fun Z => (1 - δ) * n < (Z.card : ℝ)) := by
        intro Z hZ
        rw [mem_filter] at hZ
        rw [mem_union, mem_filter, mem_filter]
        by_cases h1 : δ * n ≤ Z.card
        · right; exact ⟨hZ.1, lt_of_not_ge fun h2 => hZ.2 ⟨h1, h2⟩⟩
        · left; exact ⟨hZ.1, lt_of_not_ge h1⟩
      have hcard : ((P.powerset.filter (fun Z => ¬ Mid Z)).card : ℝ) ≤
          2 * (2 : ℝ) ^ (entropy2 δ * n) := by
        have hc := card_le_card hsub
        have hu := card_union_le (P.powerset.filter (fun Z => (Z.card : ℝ) < δ * n))
          (P.powerset.filter (fun Z => (1 - δ) * n < (Z.card : ℝ)))
        have hs : ((P.powerset.filter fun Z => (Z.card : ℝ) < δ * n).card : ℝ) ≤
            (2 : ℝ) ^ (entropy2 δ * n) := card_small_le P hδ (by linarith)
        have hl : ((P.powerset.filter fun Z => (1 - δ) * n < (Z.card : ℝ)).card : ℝ) ≤
            (2 : ℝ) ^ (entropy2 δ * n) := card_large_le P hδ (by linarith)
        have : ((P.powerset.filter (fun Z => ¬ Mid Z)).card : ℝ) ≤
            (P.powerset.filter (fun Z => (Z.card : ℝ) < δ * n)).card +
            (P.powerset.filter (fun Z => (1 - δ) * n < (Z.card : ℝ))).card := by
          exact_mod_cast hc.trans hu
        linarith
      calc ∑ Z ∈ P.powerset.filter (fun Z => ¬ Mid Z), (∏ l ∈ A₀, b l Z) / 2 ^ n
          ≤ ∑ _Z ∈ P.powerset.filter (fun Z => ¬ Mid Z), (1 : ℝ) / 2 ^ n :=
            sum_le_sum fun Z _ => div_le_div_of_nonneg_right
              (prod_le_one₀ (fun l _ => hb0 l Z) fun l _ => hb1 l Z) h2n'.le
        _ = (P.powerset.filter (fun Z => ¬ Mid Z)).card / 2 ^ n := by
            rw [sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ 2 * (2 : ℝ) ^ (entropy2 δ * n) / 2 ^ n :=
            div_le_div_of_nonneg_right hcard h2n'.le
        _ = a := RandMa2.two_mul_rpow_div _ n
    linarith
  -- step 5
  have hsum0 : 0 ≤ ∑ Z ∈ P.powerset, (∏ l ∈ A₀, b l Z) / 2 ^ n :=
    sum_nonneg fun Z _ => div_nonneg (prod_nonneg fun l _ => hb0 l Z) (by positivity)
  calc condProbG A₀ P V (coreG A₀ P d w)
      ≤ (∑ σ, (∑ Z ∈ P.powerset, F Z σ) ^ q) / Fintype.card (Fin N → PermOn P) := h1
    _ ≤ (∑ Z ∈ P.powerset, ((∑ σ, F Z σ ^ q) / Fintype.card (Fin N → PermOn P)) ^
          (1 / (q : ℝ))) ^ q := h2
    _ = (∑ Z ∈ P.powerset, (∏ l ∈ A₀, b l Z) / 2 ^ n) ^ q := by
        rw [sum_congr rfl fun Z _ => h3 Z]
    _ ≤ (a + e) ^ q := pow_le_pow_left₀ hsum0 h4 q

end RDMA

end EpRigidity
