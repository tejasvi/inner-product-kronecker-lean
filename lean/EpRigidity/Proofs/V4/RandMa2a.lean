import EpRigidity.Proofs.V4.RandEntropy

/-!
# Lemma 7.43, first step: a fixed assignment of the column values

Abstract setting: the values on a set `P` of indices are assigned by bijections `σ_l` of `P`
(`assignU P V σ`), the other indices `F = Pᶜ` carry fresh uniforms. Prefix gates `A1` have the
pattern `{p ∈ P : u_l(p) ≤ u_l(f) − γ_l}` on a fresh index `f`, suffix gates `A2` the pattern
`{p ∈ P : u_l(f) + γ_l ≤ u_l(p)}`. For fixed `σ`, the fresh indices are independent rows
(`rows_prod`), and each row hits a prescribed parity vector with probability at most
`X(σ) = 2^{−|P|} ∑_{Z⊆P} ∏_{l∈A1∪A2} |φ_l(Z; σ_l)|` (`fourier_bound`), so the event has
probability at most `X(σ)^{|F|}` (`per_sigma`).
-/

open Finset MeasureTheory
open scoped ENNReal

namespace EpRigidity

namespace RandMa2

open RandBasic RandPi RandRows RandFourier RandPerm Classical

variable {k N : ℕ}

/-- The pattern of gate `l` on a fresh index with uniform `t`, the values on `P` being assigned by
`τ`: a prefix for `l ∈ A1`, a suffix otherwise. -/
noncomputable def patY (α : ℝ) (P : Finset (Fin k)) (A1 : Finset (Fin N)) (γ : Fin N → ℝ)
    (V : Fin N → Fin k → ℝ) (l : Fin N) (τ : PermOn P) (t : ℝ) : Finset (Fin k) :=
  if l ∈ A1 then P.filter fun p => rpW α k (V l (τ.1 p)) ≤ rpW α k t - γ l
  else P.filter fun p => rpW α k t + γ l ≤ rpW α k (V l (τ.1 p))

theorem patY_meas (α : ℝ) (P : Finset (Fin k)) (A1 : Finset (Fin N)) (γ : Fin N → ℝ)
    (V : Fin N → Fin k → ℝ) (l : Fin N) (τ : PermOn P) (p : Fin k) :
    MeasurableSet {t | p ∈ patY α P A1 γ V l τ t} := by
  unfold patY
  by_cases hl : l ∈ A1
  · simp only [if_pos hl, mem_filter]
    exact MeasurableSet.inter (MeasurableSet.const _)
      (measurableSet_le measurable_const ((measurable_rpW α k).sub measurable_const))
  · simp only [if_neg hl, mem_filter]
    exact MeasurableSet.inter (MeasurableSet.const _)
      (measurableSet_le ((measurable_rpW α k).add measurable_const) measurable_const)

/-- The event of the abstract lemma: the swap responses equal `M'` on `F × P`. -/
def coreEvent (α : ℝ) (P : Finset (Fin k)) (A1 A2 : Finset (Fin N)) (γ : Fin N → ℝ)
    (M' : Fin k → Fin k → ZMod 2) (U : Fin N × Fin k → ℝ) : Prop :=
  ∀ f ∈ Pᶜ, ∀ p ∈ P,
    (∑ l ∈ A1, if γ l ≤ wts α U l f - wts α U l p then (1 : ZMod 2) else 0) +
      (∑ l ∈ A2, if γ l ≤ wts α U l p - wts α U l f then (1 : ZMod 2) else 0) = M' f p

/-- `φ_l(Z; τ) = 𝔼(−1)^{|Z ∩ Y_l(t)|}`. -/
noncomputable def phiL (α : ℝ) (P : Finset (Fin k)) (A1 : Finset (Fin N)) (γ : Fin N → ℝ)
    (V : Fin N → Fin k → ℝ) (l : Fin N) (τ : PermOn P) (Z : Finset (Fin k)) : ℝ :=
  ∫ t, (-1 : ℝ) ^ (Z ∩ patY α P A1 γ V l τ t).card ∂unif01

theorem zmod2_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b
  · left; rfl
  · right; rfl

theorem zmod2_cast_eq_iff (c : ℕ) (b : ZMod 2) :
    ((c : ZMod 2) = b) ↔ Even (c + if b = 1 then 1 else 0) := by
  rcases zmod2_cases b with rfl | rfl
  · rw [if_neg zero_ne_one, add_zero]
    exact ZMod.natCast_eq_zero_iff_even
  · rw [if_pos rfl, Nat.even_add_one, Nat.not_even_iff_odd]
    exact ZMod.natCast_eq_one_iff_odd

theorem parity_meas (A : Finset (Fin N)) (P : Finset (Fin k)) (Y : Fin N → ℝ → Finset (Fin k))
    (hY : ∀ l p, MeasurableSet {t | p ∈ Y l t}) (v : Finset (Fin k)) :
    MeasurableSet {z : Fin N → ℝ | ∀ p ∈ P,
      Even ((A.filter fun l => p ∈ Y l (z l)).card + if p ∈ v then 1 else 0)} := by
  have hset : {z : Fin N → ℝ | ∀ p ∈ P,
      Even ((A.filter fun l => p ∈ Y l (z l)).card + if p ∈ v then 1 else 0)} =
      ⋂ p ∈ P, (fun z : Fin N → ℝ => ((if p ∈ v then (-1 : ℝ) else 1) *
        ∏ l ∈ A, (if p ∈ Y l (z l) then (-1 : ℝ) else 1))) ⁻¹' {1} := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    refine forall₂_congr fun p _ => ?_
    have e : (if p ∈ v then (-1 : ℝ) else 1) * ∏ l ∈ A, (if p ∈ Y l (z l) then (-1 : ℝ) else 1) =
        (-1 : ℝ) ^ ((A.filter fun l => p ∈ Y l (z l)).card + if p ∈ v then 1 else 0) := by
      rw [prod_ite, prod_const_one, mul_one, prod_const, pow_add, mul_comm]
      split_ifs <;> simp
    rw [e, neg_one_pow_eq_one_iff_even (by norm_num)]
  rw [hset]
  refine MeasurableSet.biInter (Set.to_countable _) fun p _ => ?_
  refine (Measurable.mul measurable_const ?_) (measurableSet_singleton 1)
  exact Finset.measurable_prod _ fun l _ =>
    Measurable.ite ((hY l p).preimage (measurable_pi_apply l)) measurable_const measurable_const

/-- For a fixed assignment `σ`, the event has probability at most `X(σ)^{|F|}`. -/
theorem per_sigma (α : ℝ) (P : Finset (Fin k)) (A1 A2 : Finset (Fin N)) (γ : Fin N → ℝ)
    (M' : Fin k → Fin k → ZMod 2) (V : Fin N → Fin k → ℝ) (hdisj : Disjoint A1 A2)
    (σ : Fin N → PermOn P) :
    (weightLaw (Fin N × Fin k)).real {U | coreEvent α P A1 A2 γ M' (assignU P V σ U)} ≤
      ((∑ Z ∈ P.powerset, ∏ l ∈ A1 ∪ A2, |phiL α P A1 γ V l (σ l) Z|) / 2 ^ P.card) ^
        Pᶜ.card := by
  set A := A1 ∪ A2
  set Y : Fin N → ℝ → Finset (Fin k) := fun l t => patY α P A1 γ V l (σ l) t with hYdef
  have hY : ∀ l p, MeasurableSet {t | p ∈ Y l t} := fun l p => patY_meas α P A1 γ V l (σ l) p
  set v : Fin k → Finset (Fin k) := fun f => P.filter fun p => M' f p = 1
  set B : Fin k → Set (Fin N → ℝ) := fun f => if f ∈ P then Set.univ else
    {z | ∀ p ∈ P, Even ((A.filter fun l => p ∈ Y l (z l)).card + if p ∈ v f then 1 else 0)}
  have hBm : ∀ f, MeasurableSet (B f) := by
    intro f
    simp only [B]
    split_ifs
    · exact MeasurableSet.univ
    · exact parity_meas A P Y hY (v f)
  -- the event in terms of the rows
  have hevent : {U | coreEvent α P A1 A2 γ M' (assignU P V σ U)} =
      {U | ∀ f, (fun l => U (l, f)) ∈ B f} := by
    ext U
    simp only [Set.mem_setOf_eq, coreEvent, B]
    refine forall_congr' fun f => ?_
    by_cases hf : f ∈ P
    · simp only [hf, if_true, Set.mem_univ, iff_true]
      intro hf'
      exact absurd hf (mem_compl.mp hf')
    · simp only [hf, if_false, Set.mem_setOf_eq, mem_compl, not_false_eq_true, true_implies]
      refine forall₂_congr fun p hp => ?_
      have hwf : ∀ l, wts α (assignU P V σ U) l f = rpW α k (U (l, f)) := fun l => by
        simp [wts, assignU, hf]
      have hwp : ∀ l, wts α (assignU P V σ U) l p = rpW α k (V l ((σ l).1 p)) := fun l => by
        simp [wts, assignU, hp]
      simp only [hwf, hwp]
      rw [sum_boole, sum_boole, ← Nat.cast_add, zmod2_cast_eq_iff]
      have hcnt : (A.filter fun l => p ∈ Y l (U (l, f))).card =
          (A1.filter fun l => γ l ≤ rpW α k (U (l, f)) - rpW α k (V l ((σ l).1 p))).card +
          (A2.filter fun l => γ l ≤ rpW α k (V l ((σ l).1 p)) - rpW α k (U (l, f))).card := by
        rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hdisj)]
        congr 1
        · refine congrArg card (filter_congr fun l hl => ?_)
          simp only [hYdef, patY, if_pos hl, mem_filter, hp, true_and]
          constructor <;> intro h <;> linarith
        · refine congrArg card (filter_congr fun l hl => ?_)
          have hl1 : l ∉ A1 := disjoint_right.mp hdisj hl
          simp only [hYdef, patY, if_neg hl1, mem_filter, hp, true_and]
          constructor <;> intro h <;> linarith
      rw [hcnt]
      simp only [v, mem_filter, hp, true_and]
  rw [hevent, rows_prod B hBm]
  set X := (∑ Z ∈ P.powerset, ∏ l ∈ A, |phiL α P A1 γ V l (σ l) Z|) / 2 ^ P.card
  have hX : ∀ f ∈ Pᶜ, (weightLaw (Fin N)).real (B f) ≤ X := by
    intro f hf
    have hf' : f ∉ P := mem_compl.mp hf
    simp only [B, if_neg hf']
    exact fourier_bound A P Y hY (v f)
  have hsplit : ∏ f, (weightLaw (Fin N)).real (B f) = ∏ f ∈ Pᶜ, (weightLaw (Fin N)).real (B f) := by
    rw [← prod_compl_mul_prod P]
    have : ∏ f ∈ P, (weightLaw (Fin N)).real (B f) = 1 := by
      refine prod_eq_one fun f hf => ?_
      simp only [B, if_pos hf]
      simp
    rw [this, mul_one]
  rw [hsplit]
  calc ∏ f ∈ Pᶜ, (weightLaw (Fin N)).real (B f) ≤ ∏ _f ∈ Pᶜ, X :=
        prod_le_prod₀ (fun f _ => measureReal_nonneg) hX
    _ = X ^ Pᶜ.card := prod_const X

end RandMa2

end EpRigidity
