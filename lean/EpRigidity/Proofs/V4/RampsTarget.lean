import EpRigidity.Proofs.V4.TorusOps
import EpRigidity.Statements.S7Ramps

/-!
# Lemma 7.70 (the target is dense)

Let `Γ` be a nonempty list of `σ` steps with distinct offsets `O`, `Φ = ∏_{s∈Γ} D_s E_s` over `𝔽₂`,
and `M[i,j] = (1 + y_i) y_j`.

* Since `Φ` annihilates the additive part `y_j`, the expansion of `Φ` gives
  `(ΦM)[i,j] = ∑_{α,β} y_{i+α·s} G₁^{⊗σ}[α,β] y_{j+β·s}`, the coefficients of `D_sE_s` being
  `G₁ = [[1,1,0],[1,0,1],[0,1,1]]` modulo `2`.
* `G₁ = B₁ᵀB₁` over `𝔽₂` with `B₁ = [[1,1,0],[0,1,1]]`, so `(ΦM)[i,j] = ∑_ε W_ε W'_ε` with
  `W_ε = ∑_α B_ε(α) y_{i+α·s}`, `W'_ε = ∑_β B_ε(β) y_{j+β·s}` and `B_ε(α) = ∏_t B₁(ε_t, α_t)`,
  `ε ∈ {0,1}^σ`.
* If `(i+O) ∩ (j+O) = ∅`, the additive map `y ↦ (W, W')` onto `(𝔽₂^{2^σ})²` is surjective
  (put `y_{i+2ε·s} = w_ε`, `y_{j+2ε·s} = w'_ε` and `y = 0` elsewhere; `B_ε(2ε') = [ε = ε']`), so
  it pushes the uniform measure forward to the uniform measure, and a uniform pair of vectors in
  `𝔽₂^n` has inner product `1` with probability `½(1 − 2^{−n})`, `n = 2^σ`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace EpRigidity

namespace TP

/-! ## Counting with additive maps -/

/-- A surjective additive map pushes the uniform measure forward to the uniform measure. -/
theorem card_filter_comp_hom {G H : Type*} [AddGroup G] [AddGroup H] [Fintype G] [Fintype H]
    [DecidableEq H] (φ : G →+ H) (hφ : Function.Surjective φ) (P : H → Prop) [DecidablePred P] :
    (univ.filter fun g => P (φ g)).card * Fintype.card H =
      (univ.filter P).card * Fintype.card G := by
  classical
  set c := (univ.filter fun g => φ g = 0).card
  have hfib : ∀ h : H, (univ.filter fun g => φ g = h).card = c := by
    intro h
    obtain ⟨g, rfl⟩ := hφ h
    exact AddMonoidHom.card_fiber_eq_of_mem_range φ ⟨g, rfl⟩ ⟨0, map_zero φ⟩
  have h1 : (univ.filter fun g => P (φ g)).card = (univ.filter P).card * c := by
    rw [card_eq_sum_card_fiberwise (f := φ) (t := univ.filter P)
      (fun g hg => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hg).2⟩)]
    rw [← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun h hh => ?_
    rw [filter_filter, ← hfib h]
    congr 1
    ext g
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun hg => hg.2
    · intro hg
      exact ⟨hg ▸ (mem_filter.mp hh).2, hg⟩
  have h2 : Fintype.card G = Fintype.card H * c := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := φ) (t := univ) (fun _ _ => mem_univ _)]
    rw [← card_univ (α := H), ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun h _ => hfib h
  rw [h1, h2]
  ring

/-- Uniform pairs of vectors over `𝔽₂` have inner product `1` with probability `½(1 − 2^{−n})`. -/
theorem card_dot_eq_one (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ((univ.filter fun w : (ι → ZMod 2) × (ι → ZMod 2) => ∑ k, w.1 k * w.2 k = 1).card : ℝ) * 2 =
      ((2 : ℝ) ^ Fintype.card ι - 1) * 2 ^ Fintype.card ι := by
  classical
  have hsplit : (univ.filter fun w : (ι → ZMod 2) × (ι → ZMod 2) => ∑ k, w.1 k * w.2 k = 1).card =
      ∑ w : ι → ZMod 2, (univ.filter fun w' : ι → ZMod 2 => ∑ k, w k * w' k = 1).card := by
    rw [card_filter, Fintype.sum_prod_type]
    exact sum_congr rfl fun w _ => (card_filter _ _).symm
  have hw : ∀ w : ι → ZMod 2,
      ((univ.filter fun w' : ι → ZMod 2 => ∑ k, w k * w' k = 1).card : ℝ) * 2 =
        if w = 0 then 0 else 2 ^ Fintype.card ι := by
    intro w
    by_cases h0 : w = 0
    · rw [if_pos h0]
      subst h0
      simp
    · rw [if_neg h0]
      obtain ⟨k₀, hk₀⟩ : ∃ k, w k ≠ 0 := by
        by_contra h
        push Not at h
        exact h0 (funext h)
      have hk1 : w k₀ = 1 := by
        have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
        exact this _ hk₀
      let φ : (ι → ZMod 2) →+ ZMod 2 :=
        { toFun := fun w' => ∑ k, w k * w' k
          map_zero' := by simp
          map_add' := fun x y => by simp [mul_add, sum_add_distrib] }
      have hφ : Function.Surjective φ := by
        intro z
        refine ⟨Pi.single k₀ z, ?_⟩
        simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [Finset.sum_eq_single k₀]
        · simp [hk1]
        · intro k _ hk
          simp [hk]
        · simp
      have := card_filter_comp_hom φ hφ (fun z => z = 1)
      have h1 : (univ.filter fun z : ZMod 2 => z = 1).card = 1 := by decide
      rw [h1, ZMod.card, Fintype.card_fun, ZMod.card, one_mul] at this
      exact_mod_cast this
  rw [hsplit]
  push_cast
  rw [sum_mul]
  simp_rw [hw]
  rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
  have hc : ((univ.filter fun w : ι → ZMod 2 => ¬ w = 0).card : ℝ) = 2 ^ Fintype.card ι - 1 := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (ι → ZMod 2)))
      (fun w => w = 0)
    have h0 : (univ.filter fun w : ι → ZMod 2 => w = 0).card = 1 := by
      rw [filter_eq' univ 0]
      simp
    rw [h0, card_univ, Fintype.card_fun, ZMod.card] at this
    have : ((univ.filter fun w : ι → ZMod 2 => ¬ w = 0).card : ℝ) + 1 = 2 ^ Fintype.card ι := by
      exact_mod_cast (by omega : (univ.filter fun w : ι → ZMod 2 => ¬ w = 0).card + 1 =
        2 ^ Fintype.card ι)
    linarith
  rw [hc]

/-! ## The matrices `G₁` and `B₁` -/

/-- `B₁[e, γ] = [e ≤ γ ≤ e + 1]`. -/
def B1 : Fin 2 → Fin 3 → ZMod 2 := ![![1, 1, 0], ![0, 1, 1]]

/-- `e ↦ 2e`. -/
def twice : Fin 2 → Fin 3 := ![0, 2]

theorem G1_eq (a b : Fin 3) : G1 a b = ∑ e : Fin 2, B1 e a * B1 e b := by
  fin_cases a <;> fin_cases b <;> decide

theorem B1_twice (e e' : Fin 2) : B1 e (twice e') = if e = e' then 1 else 0 := by
  fin_cases e <;> fin_cases e' <;> decide

theorem cD_cast (a b : Fin 3) : ((cD a b : ℤ) : ZMod 2) = G1 a b := by
  fin_cases a <;> fin_cases b <;> decide

theorem twice_injective : Function.Injective twice := by decide

variable {p : ℕ} [NeZero p]

/-- `B_ε(α) = ∏_t B₁(ε_t, α_t)`. -/
def Beps {σ : ℕ} (ε : Fin σ → Fin 2) (α : Fin σ → Fin 3) : ZMod 2 := ∏ t, B1 (ε t) (α t)

theorem prod_G1 {σ : ℕ} (α β : Fin σ → Fin 3) :
    ∏ t, G1 (α t) (β t) = ∑ ε : Fin σ → Fin 2, Beps ε α * Beps ε β := by
  simp_rw [G1_eq]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun ε _ => ?_
  rw [Beps, Beps, ← prod_mul_distrib]

theorem Beps_twice {σ : ℕ} (ε ε' : Fin σ → Fin 2) :
    Beps ε (fun t => twice (ε' t)) = if ε = ε' then 1 else 0 := by
  simp only [Beps, B1_twice]
  rw [prod_boole]
  congr 1
  simp [funext_iff]

/-- The identity part of Lemma 7.70, with the expansion of `Φ`. -/
theorem phiOp_target (Γ : List (ZMod p)) (hΓ : Γ ≠ []) (y : ZMod p → ZMod 2) (i j : ZMod p) :
    phiOp Γ (Matrix.of fun a b => (1 + y a) * y b) i j =
      ∑ α : Fin Γ.length → Fin 3, ∑ β : Fin Γ.length → Fin 3,
        y (i + off Γ α) * (∏ t, G1 (α t) (β t)) * y (j + off Γ β) := by
  have hM : (Matrix.of fun a b => (1 + y a) * y b : TMat p (ZMod 2)) =
      Matrix.of (fun a b => y a * y b) + Matrix.of (fun a b => (0 : ZMod 2) + y b) :=
    Matrix.ext fun a b => by simp; ring
  rw [hM, phiOp_add, phiOp_additive hΓ, add_zero, phiOp_apply]
  refine sum_congr rfl fun α _ => sum_congr rfl fun β _ => ?_
  simp only [cD_cast, Matrix.of_apply]
  ring

/-- `W_ε = ∑_α B_ε(α) y_{i+α·s}`. -/
def Wvec (Γ : List (ZMod p)) (i : ZMod p) (y : ZMod p → ZMod 2) (ε : Fin Γ.length → Fin 2) :
    ZMod 2 :=
  ∑ α : Fin Γ.length → Fin 3, Beps ε α * y (i + off Γ α)

theorem sum_reorder3 {A B C M : Type*} [Fintype A] [Fintype B] [Fintype C] [AddCommMonoid M]
    (F : A → B → C → M) : ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ a, ∑ b, F a b c := by
  calc ∑ a, ∑ b, ∑ c, F a b c = ∑ a, ∑ c, ∑ b, F a b c := sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, F a b c := Finset.sum_comm

theorem target_eq_dot (Γ : List (ZMod p)) (hΓ : Γ ≠ []) (y : ZMod p → ZMod 2) (i j : ZMod p) :
    phiOp Γ (Matrix.of fun a b => (1 + y a) * y b) i j =
      ∑ ε, Wvec Γ i y ε * Wvec Γ j y ε := by
  rw [phiOp_target Γ hΓ]
  unfold Wvec
  have h : ∀ α β, y (i + off Γ α) * (∏ t, G1 (α t) (β t)) * y (j + off Γ β) =
      ∑ ε : Fin Γ.length → Fin 2, (Beps ε α * y (i + off Γ α)) * (Beps ε β * y (j + off Γ β)) := by
    intro α β
    rw [prod_G1, mul_sum, sum_mul]
    exact sum_congr rfl fun ε _ => by ring
  simp_rw [h]
  rw [sum_reorder3]
  refine sum_congr rfl fun ε _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun α _ => ?_
  rw [mul_sum]

/-- The additive map `y ↦ (W, W')`. -/
def Psi (Γ : List (ZMod p)) (i j : ZMod p) :
    (ZMod p → ZMod 2) →+ ((Fin Γ.length → Fin 2) → ZMod 2) × ((Fin Γ.length → Fin 2) → ZMod 2) where
  toFun y := (Wvec Γ i y, Wvec Γ j y)
  map_zero' := by
    ext ε <;> simp [Wvec]
  map_add' y y' := by
    ext ε <;> simp [Wvec, mul_add, sum_add_distrib]

theorem Psi_surjective (Γ : List (ZMod p)) (hD : DistinctOffsets Γ) {i j : ZMod p}
    (hdisj : Disjoint ((offsets Γ).image (i + ·)) ((offsets Γ).image (j + ·))) :
    Function.Surjective (Psi Γ i j) := by
  classical
  have hoff : Function.Injective (off Γ) := hD
  have htw : Function.Injective fun ε : Fin Γ.length → Fin 2 => fun t => twice (ε t) := by
    intro ε ε' h
    funext t
    exact twice_injective (congrFun h t)
  have hij : ∀ α β, i + off Γ α ≠ j + off Γ β := by
    intro α β h
    exact Finset.disjoint_left.mp hdisj (mem_image.mpr ⟨_, off_mem_offsets Γ α, rfl⟩)
      (mem_image.mpr ⟨_, off_mem_offsets Γ β, h.symm⟩)
  let e' : (Fin Γ.length → Fin 2) ⊕ (Fin Γ.length → Fin 2) → ZMod p :=
    Sum.elim (fun ε => i + off Γ fun t => twice (ε t)) (fun ε => j + off Γ fun t => twice (ε t))
  have he' : Function.Injective e' := by
    rintro (ε | ε) (ε' | ε') h <;> simp only [e', Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (htw (hoff (add_left_cancel h)))
    · exact absurd h (hij _ _)
    · exact absurd h.symm (hij _ _)
    · exact congrArg Sum.inr (htw (hoff (add_left_cancel h)))
  rintro ⟨w, w'⟩
  set y := Function.extend e' (Sum.elim w w') 0
  have hW : ∀ (c : ZMod p) (v : (Fin Γ.length → Fin 2) → ZMod 2)
      (hc : ∀ ε, y (c + off Γ fun t => twice (ε t)) = v ε)
      (hz : ∀ α, (¬ ∃ ε : Fin Γ.length → Fin 2, (fun t => twice (ε t)) = α) →
        y (c + off Γ α) = 0),
      Wvec Γ c y = v := by
    intro c v hc hz
    funext ε
    unfold Wvec
    rw [← sum_subset (subset_univ (univ.image fun ε' : Fin Γ.length → Fin 2 =>
      fun t => twice (ε' t)))]
    · rw [sum_image (fun a _ b _ h => htw h)]
      simp_rw [hc, Beps_twice]
      simp
    · intro α _ hα
      rw [hz α (fun ⟨ε', hε'⟩ => hα (mem_image.mpr ⟨ε', mem_univ _, hε'⟩)), mul_zero]
  refine ⟨y, Prod.ext (hW i w (fun ε => he'.extend_apply _ _ (Sum.inl ε)) ?_)
    (hW j w' (fun ε => he'.extend_apply _ _ (Sum.inr ε)) ?_)⟩
  · intro α hα
    apply Function.extend_apply'
    rintro ⟨ε | ε, h⟩ <;> simp only [e', Sum.elim_inl, Sum.elim_inr] at h
    · exact hα ⟨ε, hoff (add_left_cancel h)⟩
    · exact hij _ _ h.symm
  · intro α hα
    apply Function.extend_apply'
    rintro ⟨ε | ε, h⟩ <;> simp only [e', Sum.elim_inl, Sum.elim_inr] at h
    · exact hij _ _ h
    · exact hα ⟨ε, hoff (add_left_cancel h)⟩

/-- The probability part of Lemma 7.70. -/
theorem card_target_eq_one (Γ : List (ZMod p)) (hΓ : Γ ≠ []) (hD : DistinctOffsets Γ)
    {i j : ZMod p} (hdisj : Disjoint ((offsets Γ).image (i + ·)) ((offsets Γ).image (j + ·))) :
    ((univ.filter fun y : ZMod p → ZMod 2 =>
        phiOp Γ (Matrix.of fun a b => (1 + y a) * y b) i j = 1).card : ℝ) / 2 ^ p =
      (1 - (2 : ℝ) ^ (-(2 : ℝ) ^ Γ.length)) / 2 := by
  classical
  set n := Fintype.card (Fin Γ.length → Fin 2)
  have hn : n = 2 ^ Γ.length := by simp [n]
  have hfib := card_filter_comp_hom (Psi Γ i j) (Psi_surjective Γ hD hdisj)
    (fun v => ∑ ε, v.1 ε * v.2 ε = 1)
  have hdot := card_dot_eq_one (Fin Γ.length → Fin 2)
  have heq : (univ.filter fun y : ZMod p → ZMod 2 =>
      phiOp Γ (Matrix.of fun a b => (1 + y a) * y b) i j = 1) =
      univ.filter fun y => ∑ ε, (Psi Γ i j y).1 ε * (Psi Γ i j y).2 ε = 1 := by
    refine filter_congr fun y _ => ?_
    rw [target_eq_dot Γ hΓ]
    rfl
  rw [heq]
  have hcardι : Fintype.card (Fin Γ.length → Fin 2) = 2 ^ Γ.length := by simp
  have hH : Fintype.card (((Fin Γ.length → Fin 2) → ZMod 2) × ((Fin Γ.length → Fin 2) → ZMod 2)) =
      2 ^ (2 ^ Γ.length) * 2 ^ (2 ^ Γ.length) := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, hcardι]
  have hG : Fintype.card (ZMod p → ZMod 2) = 2 ^ p := by
    rw [Fintype.card_fun, ZMod.card, ZMod.card]
  rw [hH, hG] at hfib
  rw [hcardι] at hdot
  set A := ((univ.filter fun y : ZMod p → ZMod 2 =>
      ∑ ε, (Psi Γ i j y).1 ε * (Psi Γ i j y).2 ε = 1).card : ℝ)
  set D := ((univ.filter fun v : ((Fin Γ.length → Fin 2) → ZMod 2) ×
      ((Fin Γ.length → Fin 2) → ZMod 2) => ∑ ε, v.1 ε * v.2 ε = 1).card : ℝ)
  set Q : ℝ := 2 ^ (2 ^ Γ.length)
  have hfib' : A * (Q * Q) = D * 2 ^ p := by
    simp only [A, D, Q]
    exact_mod_cast hfib
  have hQ : (0 : ℝ) < Q := by positivity
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  have hrpow : (2 : ℝ) ^ (-(2 : ℝ) ^ Γ.length) = Q⁻¹ := by
    rw [Real.rpow_neg (by norm_num)]
    congr 1
    rw [show (2 : ℝ) ^ Γ.length = ((2 ^ Γ.length : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
  have key : A * 2 * Q = (Q - 1) * 2 ^ p := by
    have h1 : (A * 2 * Q) * Q = ((Q - 1) * 2 ^ p) * Q := by
      linear_combination 2 * hfib' + (2 : ℝ) ^ p * hdot
    exact mul_right_cancel₀ hQ.ne' h1
  rw [hrpow, div_eq_div_iff h2p.ne' two_ne_zero]
  field_simp
  linear_combination key

end TP

open TP

/-- **Lemma 7.70.** -/
theorem nc_lem_target_holds : nc_lem_target := by
  intro p _ hp Γ hΓ _ _ hD
  refine ⟨fun y i j => ?_, fun i j hdisj => ?_⟩
  · exact phiOp_target Γ hΓ y i j
  · exact card_target_eq_one Γ hΓ hD hdisj


end EpRigidity
