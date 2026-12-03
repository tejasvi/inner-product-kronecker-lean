import EpRigidity.Proofs.V4.ActEsseen
import EpRigidity.Proofs.V3.DTActivity
import EpRigidity.Statements.S7Act

/-!
# Lemma 7.11 (small balls and activity)

(a) For `u ≠ 0`, uniform bits `x` and `λ` with `|u_j| ≤ 2πλ` for all `j`,
`Pr[|⟨u, x⟩ − z| ≤ λ] ≤ 2 C_E λ/‖u‖₂` (`tp_lem_act_a_holds`): Esseen's inequality
`ActEsseen.card_window_sharp`, transported from subsets to Boolean vectors.

(b) Conditioning on `x_H`. If `u` vanishes on `H` and `z(x)` depends on `x` only through `x_H`, the
number of `x` with `|⟨u, x⟩ − z(x)| ≤ λ` is `2^{−k}` times the number of pairs `(x, x')` with
`|⟨u, x'⟩ − z(x)| ≤ λ`: the involution `(x, x') ↦ (x_H x'_{[k]∖H}, x'_H x_{[k]∖H})` maps the second
set onto the pairs whose first entry lies in the first set. By (a) for each fixed `x`, the second
count is at most `2^k · 2C_Eλ/‖u‖₂ · 2^k` (`card_window_cond`). For part (b) take `u = w°`,
`z(x) = Z(ω, x) − ⟨w − w°, x⟩` and `λ = 2hτ‖w°‖₂`: as `G ∩ H = ∅`,
`hρ_G(w) ≤ 2h‖w°‖_∞ ≤ λ`, and `|w°_i| ≤ τ‖w°‖₂ ≤ 2πλ`. The bound is `2C_Eλ/‖w°‖₂ = 4C_E hτ`,
and `4C_E < 20.5` since `C_E < 5.12` (`CE_lt`).

(c) Part (a) for the `2k` bits `(x, y)` and the vector `(w, v)`, with `λ = 2hτ‖(w, v)‖₂`.
-/

open Finset Real

namespace EpRigidity

namespace ActLemma

open TP Classical

/-- Esseen's inequality for Boolean vectors. -/
theorem card_window_bvec_sharp {k : ℕ} (u : Fin k → ℝ) (hu : u ≠ 0) (a lam : ℝ) (hlam : 0 < lam)
    (hM : ∀ i, |u i| ≤ 2 * π * lam) :
    ((univ.filter fun x : BVec k => |∑ i, u i * bval x i - a| ≤ lam).card : ℝ) ≤
      2 * CE * lam / Real.sqrt (∑ i, u i ^ 2) * 2 ^ k := by
  have h := ActEsseen.card_window_sharp k u hu a lam hlam hM
  have hle : (univ.filter fun x : BVec k => |∑ i, u i * bval x i - a| ≤ lam).card ≤
      (univ.filter fun S : Finset (Fin k) => |∑ i ∈ S, u i - a| ≤ lam).card := by
    rw [← card_image_of_injective _ DT.toSet_injective]
    apply card_le_card
    intro S hS
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hS
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    rwa [DT.sum_toSet]
  calc _ ≤ ((univ.filter fun S : Finset (Fin k) => |∑ i ∈ S, u i - a| ≤ lam).card : ℝ) := by
        exact_mod_cast hle
    _ ≤ _ := h

theorem exists_coord_ne_zero {m : ℕ} {u : Fin m → ℝ} (hu : u ≠ 0) : ∃ j, u j ≠ 0 := by
  by_contra h
  push Not at h
  exact hu (funext h)

theorem lam_pos_of {m : ℕ} {u : Fin m → ℝ} (hu : u ≠ 0) {lam : ℝ}
    (hM : ∀ j, |u j| ≤ 2 * π * lam) : 0 < lam := by
  obtain ⟨j, hj⟩ := exists_coord_ne_zero hu
  have h1 : 0 < |u j| := abs_pos.mpr hj
  have h2 := hM j
  by_contra h
  push Not at h
  have : 2 * π * lam ≤ 0 := by nlinarith [pi_pos]
  linarith

/-! ## Conditioning on the coordinates in `H` -/

/-- `x` on `H` and `x'` off `H`. -/
def mixOn {k : ℕ} (H : Finset (Fin k)) (x x' : BVec k) : BVec k :=
  fun i => if i ∈ H then x i else x' i

theorem card_bvec (k : ℕ) : Fintype.card (BVec k) = 2 ^ k := by
  simp [BVec]

/-- Counting pairs by their first entry. -/
theorem card_filter_pairs {α β : Type*} [Fintype α] [Fintype β] (P : α → β → Prop)
    [DecidablePred fun p : α × β => P p.1 p.2] [∀ a, DecidablePred (P a)] :
    (univ.filter fun p : α × β => P p.1 p.2).card =
      ∑ a : α, (univ.filter fun b : β => P a b).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.card_filter]

/-- **Small balls given `x_H`.** If `u` vanishes on `H` and `z(x)` depends only on `x_H`, then
at most `2C_Eλ/‖u‖₂ · 2^k` vectors `x` have `|⟨u, x⟩ − z(x)| ≤ λ`. -/
theorem card_window_cond {k : ℕ} (u : Fin k → ℝ) (H : Finset (Fin k)) (hu0 : ∀ i ∈ H, u i = 0)
    (hu : u ≠ 0) (z : BVec k → ℝ) (hz : ∀ x x' : BVec k, (∀ i ∈ H, x i = x' i) → z x = z x')
    (lam : ℝ) (hlam : 0 < lam) (hM : ∀ i, |u i| ≤ 2 * π * lam) :
    ((univ.filter fun x : BVec k => |∑ i, u i * bval x i - z x| ≤ lam).card : ℝ) ≤
      2 * CE * lam / Real.sqrt (∑ i, u i ^ 2) * 2 ^ k := by
  set B := 2 * CE * lam / Real.sqrt (∑ i, u i ^ 2) * 2 ^ k with hB
  set E := univ.filter fun x : BVec k => |∑ i, u i * bval x i - z x| ≤ lam with hE
  set P := univ.filter fun p : BVec k × BVec k => |∑ i, u i * bval p.2 i - z p.1| ≤ lam with hP
  set σ : BVec k × BVec k → BVec k × BVec k := fun p => (mixOn H p.1 p.2, mixOn H p.2 p.1)
    with hσ
  have hσσ : ∀ p, σ (σ p) = p := by
    intro p
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
      by_cases hi : i ∈ H <;> simp [hσ, mixOn, hi]
  have hS : ∀ x x' : BVec k, ∑ i, u i * bval (mixOn H x x') i = ∑ i, u i * bval x' i := by
    intro x x'
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ H
    · simp [hu0 i hi]
    · simp only [bval, mixOn, hi, ↓reduceIte]
  have hZ : ∀ x x' : BVec k, z (mixOn H x x') = z x :=
    fun x x' => hz _ _ fun i hi => by simp [mixOn, hi]
  -- `#P = #E · 2^k`
  have hcardP : P.card = E.card * 2 ^ k := by
    have h1 : P.card = (E ×ˢ (univ : Finset (BVec k))).card := by
      refine Finset.card_nbij' σ σ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [hP, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
        simp only [hE, coe_product, coe_filter, mem_univ, true_and, coe_univ, Set.mem_prod,
          Set.mem_ofPred_eq, Set.mem_univ, and_true, hσ]
        rw [hS, hZ]
        exact hp
      · intro p hp
        simp only [hE, coe_product, coe_filter, mem_univ, true_and, coe_univ, Set.mem_prod,
          Set.mem_ofPred_eq, Set.mem_univ, and_true] at hp
        simp only [hP, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, hσ]
        rw [hS, hZ]
        exact hp
      · intro p _
        exact hσσ p
      · intro p _
        exact hσσ p
    rw [h1, card_product, card_univ, card_bvec]
  -- `#P ≤ 2^k · B`
  have hPle : (P.card : ℝ) ≤ 2 ^ k * B := by
    rw [hP, card_filter_pairs (fun x x' : BVec k => |∑ i, u i * bval x' i - z x| ≤ lam)]
    push_cast
    calc ∑ x : BVec k, ((univ.filter fun x' : BVec k =>
            |∑ i, u i * bval x' i - z x| ≤ lam).card : ℝ)
        ≤ ∑ _x : BVec k, B := Finset.sum_le_sum fun x _ =>
          card_window_bvec_sharp u hu (z x) lam hlam hM
      _ = 2 ^ k * B := by
          rw [Finset.sum_const, card_univ, card_bvec, nsmul_eq_mul]
          push_cast
          ring
  rw [hcardP] at hPle
  push_cast at hPle
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  nlinarith

/-! ## The constant -/

/-- `C_E < 5.12`. -/
theorem CE_lt : CE < 5.12 := by
  unfold CE
  have hpi : π < 3.1416 := pi_lt_d4
  have hs : Real.sqrt (8 * π) < 5.0133 := by
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith
  nlinarith [Real.sqrt_nonneg (8 * π)]

theorem CE_pos : 0 < CE := by
  unfold CE
  have : 0 < Real.sqrt (8 * π) := Real.sqrt_pos.mpr (by positivity)
  positivity

/-- From the window bound with `λ = 2hτ‖u‖₂` to `20.5 h τ`. -/
theorem bound_205 {h τ N : ℝ} (hN : 0 < N) (hhτ : 0 ≤ h * τ) :
    2 * CE * (2 * h * (τ * N)) / N ≤ 20.5 * h * τ := by
  have h1 : 2 * CE * (2 * h * (τ * N)) / N = 4 * CE * (h * τ) := by
    field_simp
    ring
  rw [h1]
  have := CE_lt
  nlinarith

/-! ## Pairs of Boolean vectors -/

theorem pair_append_injective {k : ℕ} :
    Function.Injective fun p : BVec k × BVec k => (Fin.append p.1 p.2 : BVec (k + k)) := by
  intro p q hpq
  simp only at hpq
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · have := congrFun hpq (Fin.castAdd k i)
    rwa [Fin.append_left, Fin.append_left] at this
  · have := congrFun hpq (Fin.natAdd k i)
    rwa [Fin.append_right, Fin.append_right] at this

theorem sum_pairVec_append {k : ℕ} (w v : Fin k → ℝ) (x y : BVec k) :
    ∑ j, pairVec w v j * bval (Fin.append x y : BVec (k + k)) j =
      ∑ i, w i * bval x i + ∑ i, v i * bval y i := by
  rw [Fin.sum_univ_add]
  simp only [pairVec, bval, Fin.append_left, Fin.append_right]

end ActLemma

open ActLemma TP Classical

/-! ## Lemma 7.11 -/

/-- **Lemma 7.11(a).** -/
theorem tp_lem_act_a_holds : tp_lem_act_a := by
  intro m u hu lam hM z
  have h := card_window_bvec_sharp u hu z lam (lam_pos_of hu hM) hM
  unfold prX
  rw [div_le_iff₀ (by positivity)]
  exact h

/-- **Lemma 7.11(b).** -/
theorem tp_lem_act_b_holds : tp_lem_act_b := by
  intro k w H G τ h hGH hh hflat Ω _ _ Z hZ
  obtain ⟨hne, hflat'⟩ := hflat
  set w0 := zeroOn H w with hw0
  set N := Real.sqrt (∑ i, w0 i ^ 2) with hN
  have hNpos : 0 < N := DT.nrm_pos hne
  obtain ⟨i0, hi0⟩ := exists_coord_ne_zero hne
  have hτN : 0 < τ * N := lt_of_lt_of_le (abs_pos.mpr hi0) (hflat' i0)
  have hτ : 0 < τ := by
    by_contra hc
    push Not at hc
    have : τ * N ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hNpos.le
    linarith
  set lam := 2 * h * (τ * N) with hlam
  have hlampos : 0 < lam := by positivity
  have hM : ∀ i, |w0 i| ≤ 2 * π * lam := by
    intro i
    have h1 := hflat' i
    have h2 : τ * N ≤ 2 * π * lam := by
      rw [hlam]
      have hpi := pi_gt_three
      nlinarith
    linarith
  -- `ρ_G(w) ≤ 2τ‖w°‖₂`
  have hrho : rho G w ≤ 2 * (τ * N) := by
    unfold rho
    split_ifs with hG
    · obtain ⟨i, hi, hi'⟩ := exists_mem_eq_sup' hG w
      obtain ⟨j, hj, hj'⟩ := exists_mem_eq_inf' hG w
      rw [hi', hj']
      have hiH : i ∉ H := Finset.disjoint_left.mp hGH hi
      have hjH : j ∉ H := Finset.disjoint_left.mp hGH hj
      have h1 := abs_le.mp (hflat' i)
      have h2 := abs_le.mp (hflat' j)
      simp only [hw0, zeroOn, hiH, hjH, ↓reduceIte] at h1 h2
      linarith [h1.2, h2.1]
    · linarith
  have hhr : h * rho G w ≤ lam := by
    rw [hlam]
    nlinarith
  have hw0H : ∀ i ∈ H, w0 i = 0 := fun i hi => by simp [hw0, zeroOn, hi]
  -- the count for each `ω`
  have hper : ∀ ω : Ω, ((univ.filter fun x : BVec k =>
      -(h * rho G w) < Z ω x - ∑ i, w i * bval x i ∧
        Z ω x - ∑ i, w i * bval x i ≤ h * rho G w).card : ℝ) ≤
      2 * CE * lam / N * 2 ^ k := by
    intro ω
    set zf : BVec k → ℝ := fun x => Z ω x - ∑ i, (w i - w0 i) * bval x i with hzf
    have hzdep : ∀ x x' : BVec k, (∀ i ∈ H, x i = x' i) → zf x = zf x' := by
      intro x x' hxx
      simp only [hzf]
      rw [hZ ω x x' hxx]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ H
      · simp only [bval, hxx i hi]
      · simp [hw0, zeroOn, hi]
    have hc := card_window_cond w0 H hw0H hne zf hzdep lam hlampos hM
    refine le_trans ?_ hc
    have hsub : (univ.filter fun x : BVec k =>
        -(h * rho G w) < Z ω x - ∑ i, w i * bval x i ∧
          Z ω x - ∑ i, w i * bval x i ≤ h * rho G w) ⊆
        univ.filter fun x : BVec k => |∑ i, w0 i * bval x i - zf x| ≤ lam := by
      intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      have hsplit : ∑ i, w i * bval x i =
          ∑ i, w0 i * bval x i + ∑ i, (w i - w0 i) * bval x i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have heq : ∑ i, w0 i * bval x i - zf x = -(Z ω x - ∑ i, w i * bval x i) := by
        simp only [hzf]
        linarith
      rw [heq, abs_neg, abs_le]
      constructor <;> linarith [hx.1, hx.2]
    exact_mod_cast card_le_card hsub
  -- sum over `ω`
  have hsum : ((univ.filter fun p : Ω × BVec k =>
      -(h * rho G w) < Z p.1 p.2 - ∑ i, w i * bval p.2 i ∧
        Z p.1 p.2 - ∑ i, w i * bval p.2 i ≤ h * rho G w).card : ℝ) ≤
      Fintype.card Ω * (2 * CE * lam / N * 2 ^ k) := by
    rw [card_filter_pairs (fun (ω : Ω) (x : BVec k) =>
      -(h * rho G w) < Z ω x - ∑ i, w i * bval x i ∧
        Z ω x - ∑ i, w i * bval x i ≤ h * rho G w)]
    push_cast
    calc _ ≤ ∑ _ω : Ω, 2 * CE * lam / N * 2 ^ k := Finset.sum_le_sum fun ω _ => hper ω
      _ = _ := by rw [Finset.sum_const, card_univ, nsmul_eq_mul]
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ (by positivity)]
  have hb := bound_205 (h := h) hNpos (by positivity : 0 ≤ h * τ)
  calc _ ≤ Fintype.card Ω * (2 * CE * lam / N * 2 ^ k) := hsum
    _ = 2 * CE * lam / N * (Fintype.card Ω * 2 ^ k) := by ring
    _ ≤ 20.5 * h * τ * (Fintype.card Ω * 2 ^ k) :=
        mul_le_mul_of_nonneg_right hb (by positivity)

/-- **Lemma 7.11(c).** -/
theorem tp_lem_act_c_holds : tp_lem_act_c := by
  intro k g G τ h hh hflat
  obtain ⟨hne, hflat'⟩ := hflat
  set u := pairVec g.w g.v with hu
  set N := Real.sqrt (∑ j, u j ^ 2) with hN
  have hNpos : 0 < N := DT.nrm_pos hne
  obtain ⟨j0, hj0⟩ := exists_coord_ne_zero hne
  have hτN : 0 < τ * N := lt_of_lt_of_le (abs_pos.mpr hj0) (hflat' j0)
  have hτ : 0 < τ := by
    by_contra hc
    push Not at hc
    have : τ * N ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hNpos.le
    linarith
  set lam := 2 * h * (τ * N) with hlam
  have hlampos : 0 < lam := by positivity
  have hM : ∀ j, |u j| ≤ 2 * π * lam := by
    intro j
    have h1 := hflat' j
    have h2 : τ * N ≤ 2 * π * lam := by
      rw [hlam]
      have hpi := pi_gt_three
      nlinarith
    linarith
  have hw : ∀ i, |g.w i| ≤ τ * N := by
    intro i
    have := hflat' (Fin.castAdd k i)
    simpa [hu, pairVec, Fin.append_left] using this
  have hrho : rho G g.w ≤ 2 * (τ * N) := by
    unfold rho
    split_ifs with hG
    · obtain ⟨i, -, hi'⟩ := exists_mem_eq_sup' hG g.w
      obtain ⟨j, -, hj'⟩ := exists_mem_eq_inf' hG g.w
      rw [hi', hj']
      have h1 := abs_le.mp (hw i)
      have h2 := abs_le.mp (hw j)
      linarith [h1.2, h2.1]
    · linarith
  have hhr : h * rho G g.w ≤ lam := by
    rw [hlam]
    nlinarith
  have hcard := card_window_bvec_sharp u hne g.θ lam hlampos hM
  have hsub : ((univ.filter fun p : BVec k × BVec k =>
      -(h * rho G g.w) < g.θ - ∑ i, g.w i * bval p.1 i - ∑ i, g.v i * bval p.2 i ∧
        g.θ - ∑ i, g.w i * bval p.1 i - ∑ i, g.v i * bval p.2 i ≤ h * rho G g.w).image
        fun p : BVec k × BVec k => (Fin.append p.1 p.2 : BVec (k + k))) ⊆
      univ.filter fun x : BVec (k + k) => |∑ j, u j * bval x j - g.θ| ≤ lam := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    rw [hu, sum_pairVec_append, abs_le]
    constructor <;> linarith [hp.1, hp.2]
  have hle := card_le_card hsub
  rw [card_image_of_injective _ pair_append_injective] at hle
  unfold prXY
  beta_reduce
  rw [div_le_iff₀ (by positivity)]
  have hb := bound_205 (h := h) hNpos (by positivity : 0 ≤ h * τ)
  have h4 : (4 : ℝ) ^ k = 2 ^ (k + k) := by
    rw [pow_add, ← mul_pow]
    norm_num
  calc _ ≤ ((univ.filter fun x : BVec (k + k) => |∑ j, u j * bval x j - g.θ| ≤ lam).card : ℝ) := by
        norm_cast
        convert hle
    _ ≤ 2 * CE * lam / N * 2 ^ (k + k) := hcard
    _ ≤ 20.5 * h * τ * 4 ^ k := by
        rw [h4]
        exact mul_le_mul_of_nonneg_right hb (by positivity)

end EpRigidity
