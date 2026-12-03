import EpRigidity.Proofs.V4.ModmBand
import EpRigidity.Proofs.V4.ModmTarget
import EpRigidity.Proofs.V4.ModmSupp

/-!
# Theorems 7.74–7.75, deterministic part

A `MOD_m ∘ THR` circuit with multiplicities consists of ramp gates `g_l` (multiplicities `c_l`) and
gates additive over `ℤ_m` (multiplicities `c^a_l`); `Ξ = Ξ^a + Ξ` is the weighted sum of the gate
values.

* Swap formula: `Ξ(x^{ij}, y) − Ξ(x, y) = ∑_l c_l T^{d_l}_{u_l}[i,j]` over `ℤ_m` (`xiM_bswap_sub`).
* The additive gates contribute a matrix `α(i) + β(j)` on `x̄ × x`, so by Lemma 7.79, at every complete
  position `Φ` of the swap matrix equals `Φ W̃` with `W̃ = ∑_{active ramp gates} c_l T^{d_l}_{u_l}`
  (`phiOp_Wsw_eq`).
* At a level-one input of `W` the swap matrix is nonzero exactly on `Π` (Lemma 7.78), so by Lemma
  7.80(a) the actual value of `ΦW̃` at a complete position is compatible with `y`: it vanishes only if
  not exactly one pair of `U_Φ` hits `Π`, and is nonzero only if some pair does (`compat_of_W`).
* On a diagonal `δ`, `ΦW̃|_δ = ∑_{l ∈ A'_δ} c_l (ΦT₀,l)|_δ + ∑_{l ∈ A_δ} c_l (ΦP_l)|_δ`, a pattern
  determined by the gates in `A'_δ, A_δ` and their cut classes (at most `2p`, resp. `3^σ(p+2)+1`),
  whatever `m` is (`dvec_mem_patSetM`).
-/

open Finset

set_option linter.unusedSectionVars false

namespace EpRigidity

namespace TP

open Classical

variable {p : ℕ} [NeZero p]

/-! ## The swap formula over `ℤ_m` -/

theorem xiM_bswap_sub {k N m : ℕ} (c : Fin N → ZMod m) (g : Fin N → DirGate k) {x : BVec k}
    (y : BVec k) {i j : Fin k} (hi : x i = 0) (hj : x j = 1) :
    xiM c g (bswap x i j) y - xiM c g x y =
      ∑ l, c l * jumpZm m (g l).u (cut (g l) x y) i j := by
  unfold xiM
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [← mul_sub]
  congr 1
  unfold jumpZm
  have e1 := DT.fires_bswap_iff (g l) (y := y) hi hj
  have e2 := DT.fires_iff_cut (g l) x y
  rw [← cut_eq_DT] at e1 e2
  by_cases h1 : (g l).fires (bswap x i j) y <;> by_cases h2 : (g l).fires x y
  · rw [if_pos h1, if_pos h2, if_pos (e1.mp h1), if_pos (e2.mp h2)]
  · rw [if_pos h1, if_neg h2, if_pos (e1.mp h1), if_neg (fun h => h2 (e2.mpr h))]
  · rw [if_neg h1, if_pos h2, if_neg (fun h => h1 (e1.mpr h)), if_pos (e2.mp h2)]
  · rw [if_neg h1, if_neg h2, if_neg (fun h => h1 (e1.mpr h)), if_neg (fun h => h2 (e2.mpr h))]

theorem jumpZm_inactive {k m : ℕ} {g : DirGate k} {x y : BVec k} (h : ¬ ActiveNC g x y)
    (i j : Fin k) : jumpZm m g.u (cut g x y) i j = 0 := by
  unfold jumpZm
  unfold ActiveNC at h
  have hr := le_rho g.u i j
  have hr' := le_rho g.u j i
  rcases not_and_or.mp h with h | h
  · push Not at h
    rw [if_pos (by linarith), if_pos (by linarith), sub_self]
  · push Not at h
    rw [if_neg (by linarith), if_neg (by linarith), sub_self]

/-- A circuit of ramp gates with multiplicities in `ℤ_m`. -/
structure RCircM (p m : ℕ) where
  /-- the steps -/
  Γ : List (ZMod p)
  /-- the number of ramp gates -/
  N : ℕ
  /-- the ramp gates -/
  g : Fin N → DirGate p
  /-- their multiplicities -/
  c : Fin N → ZMod m
  /-- the perturbation bound -/
  L : ℝ
  /-- the ramp representations -/
  rep : Fin N → RampRep p

namespace RCircM

variable {m : ℕ} (C : RCircM p m)

/-- The active ramp gates. -/
noncomputable def act (x y : BVec p) : Finset (Fin C.N) :=
  univ.filter fun l => ActiveNC (C.g l) x y

/-- `T₀` of a gate over `ℤ_m`. -/
noncomputable def T0g (l : Fin C.N) (d : ℝ) : TMat p (ZMod m) :=
  bandT0 (C.rep l).a (C.rep l).b C.L (C.rep l).lam d

/-- `P` of a gate over `ℤ_m`. -/
noncomputable def Pg (l : Fin C.N) (d : ℝ) : TMat p (ZMod m) :=
  bandP (C.g l).u (C.rep l).a (C.rep l).b C.L (C.rep l).lam d

/-- `W̃ = ∑_{active ramp gates} c_l T^{d_l}_{u_l}`. -/
noncomputable def Wt (x y : BVec p) : TMat p (ZMod m) :=
  ∑ l ∈ C.act x y, C.c l • jumpTorus (R := ZMod m) (C.g l).u (cut (C.g l) x y)

/-- `A'_δ`: active gates whose coarse part is nonzero on `δ`. -/
noncomputable def A0 (x y : BVec p) (δ : ZMod p) : Finset (Fin C.N) :=
  (C.act x y).filter fun l => dvec (phiOp C.Γ (C.T0g l (cut (C.g l) x y))) δ ≠ 0

/-- `A_δ`: active gates whose band part is nonzero on `δ`. -/
noncomputable def A1 (x y : BVec p) (δ : ZMod p) : Finset (Fin C.N) :=
  (C.act x y).filter fun l => dvec (phiOp C.Γ (C.Pg l (cut (C.g l) x y))) δ ≠ 0

/-- `V = 3^σ(p+2)+1`. -/
def Vn : ℕ := 3 ^ C.Γ.length * (p + 2) + 1

/-- `log₂(2pN)`. -/
noncomputable def lT : ℝ := Real.logb 2 (C.N * (2 * (p : ℝ)))

/-- `log₂(NV)`. -/
noncomputable def lV : ℝ := Real.logb 2 (C.N * (3 ^ C.Γ.length * ((p : ℝ) + 2) + 1))

/-- `B_δ = |A'_δ| log₂(2pN) + |A_δ| log₂(NV)`. -/
noncomputable def Bd (x y : BVec p) (δ : ZMod p) : ℝ :=
  (C.A0 x y δ).card * C.lT + (C.A1 x y δ).card * C.lV

theorem Wt_apply (x y : BVec p) (a b : ZMod p) :
    C.Wt x y a b = ∑ l, C.c l * jumpZm m (C.g l).u (cut (C.g l) x y) (ofZ a) (ofZ b) := by
  unfold Wt
  rw [Matrix.sum_apply]
  symm
  rw [← sum_filter_add_sum_filter_not univ (fun l => ActiveNC (C.g l) x y)]
  have h0 : ∑ l ∈ univ.filter (fun l => ¬ ActiveNC (C.g l) x y),
      C.c l * jumpZm m (C.g l).u (cut (C.g l) x y) (ofZ a) (ofZ b) = 0 :=
    sum_eq_zero fun l hl => by rw [jumpZm_inactive (mem_filter.mp hl).2, mul_zero]
  rw [h0, add_zero]
  refine sum_congr rfl fun l _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  rfl

end RCircM

/-! ## The swap matrix and `ΦW̃` -/

/-- The swap matrix of `Ξ` at `(x,y)`, on the torus. -/
noncomputable def Wsw {m : ℕ} (Ξ : BVec p → BVec p → ZMod m) (x y : BVec p) : TMat p (ZMod m) :=
  Matrix.of fun a b => Ξ (bswap x (ofZ a) (ofZ b)) y - Ξ x y

theorem phiOp_Wsw_eq {m Na : ℕ} (C : RCircM p m) (hΓ : C.Γ ≠ []) (ga : Fin Na → DirGate p)
    (ca : Fin Na → ZMod m) (hadd : ∀ l, IsAdditiveDirZm m (ga l).u) (x y : BVec p) {i j : ZMod p}
    (hc : Complete C.Γ x i j) :
    phiOp C.Γ (Wsw (fun x y => xiM ca ga x y + xiM C.c C.g x y) x y) i j =
      phiOp C.Γ (C.Wt x y) i j := by
  choose α β hαβ using fun l => hadd l x (cut (ga l) x y)
  rw [← sub_eq_zero, ← Matrix.sub_apply, ← phiOp_sub]
  refine phiOp_eq_zero_of_additive hΓ (fun a => ∑ l, ca l * α l (ofZ a))
    (fun b => ∑ l, ca l * β l (ofZ b)) fun o ho o' ho' => ?_
  have h1 := hc.1 o ho
  have h2 := hc.2 o' ho'
  simp only [Matrix.sub_apply, Wsw, Matrix.of_apply]
  rw [C.Wt_apply]
  have e : xiM ca ga (bswap x (ofZ (i + o)) (ofZ (j + o'))) y + xiM C.c C.g
      (bswap x (ofZ (i + o)) (ofZ (j + o'))) y - (xiM ca ga x y + xiM C.c C.g x y) =
      (xiM ca ga (bswap x (ofZ (i + o)) (ofZ (j + o'))) y - xiM ca ga x y) +
        (xiM C.c C.g (bswap x (ofZ (i + o)) (ofZ (j + o'))) y - xiM C.c C.g x y) := by ring
  rw [e, xiM_bswap_sub ca ga y h1 h2, xiM_bswap_sub C.c C.g y h1 h2, add_sub_cancel_right]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [hαβ l _ _ h1 h2]
  ring

/-- Compatibility of `ΦW̃` with `y` at a complete position. -/
theorem compat_of_W {m q Na : ℕ} (hm : 2 ≤ m) (hq : 3 ≤ q) (C : RCircM p m) (hΓ : C.Γ ≠ [])
    (hD : DistinctOffsets C.Γ) (ga : Fin Na → DirGate p) (ca : Fin Na → ZMod m)
    (hadd : ∀ l, IsAdditiveDirZm m (ga l).u) {W : Set (BVec p × BVec p)} (hW : SwapClosed W)
    (hC : ∀ x y, (x, y) ∈ W → (xiM ca ga x y + xiM C.c C.g x y ≠ 0 ↔ IPq q x y))
    {x y : BVec p} (hxy : (x, y) ∈ W) (hlev : OnLevel q 1 x y) {i j : ZMod p}
    (hc : Complete C.Γ x i j) :
    (phiOp C.Γ (C.Wt x y) i j = 0 → cntP C.Γ x y i j ≠ 1) ∧
      (phiOp C.Γ (C.Wt x y) i j ≠ 0 → cntP C.Γ x y i j ≠ 0) := by
  set Ξ : BVec p → BVec p → ZMod m := fun x y => xiM ca ga x y + xiM C.c C.g x y
  obtain ⟨-, hsw⟩ := supp_generic Ξ hq hlev (hC x y hxy) (fun a b ha hb =>
    hC _ _ (hW x y hxy a b ha hb))
  have hWs : ∀ a b, x (ofZ a) = 0 → x (ofZ b) = 1 → (Wsw Ξ x y a b ≠ 0 ↔ PiS x y a b) := by
    intro a b ha hb
    simp only [Wsw, Matrix.of_apply]
    rw [hsw _ _ ha hb]
    simp only [PiS, ha, hb, true_and]
  have ht := phiOp_target_m hm hD hWs hc
  rw [phiOp_Wsw_eq C hΓ ga ca hadd x y hc] at ht
  constructor
  · intro h0 h1
    exact ht.2 h1 h0
  · intro h0 h1
    exact h0 (ht.1 h1)

/-! ## Encoding the restriction of `ΦW̃` to a diagonal -/

theorem dvec_smul {m : ℕ} (c : ZMod m) (X : TMat p (ZMod m)) (δ : ZMod p) :
    dvec (c • X) δ = c • dvec X δ := rfl

namespace RCircM

variable {m : ℕ} (C : RCircM p m)

theorem dvec_phi_Wt (hΓ : C.Γ ≠ []) (x y : BVec p) (δ : ZMod p) :
    dvec (phiOp C.Γ (C.Wt x y)) δ =
      ∑ l ∈ C.A0 x y δ, C.c l • dvec (phiOp C.Γ (C.T0g l (cut (C.g l) x y))) δ +
        ∑ l ∈ C.A1 x y δ, C.c l • dvec (phiOp C.Γ (C.Pg l (cut (C.g l) x y))) δ := by
  unfold Wt
  rw [phiOp_sum, dvec_sum]
  have e : ∀ l ∈ C.act x y, dvec (phiOp C.Γ (C.c l • jumpTorus (R := ZMod m) (C.g l).u
      (cut (C.g l) x y))) δ = C.c l • dvec (phiOp C.Γ (C.T0g l (cut (C.g l) x y))) δ +
        C.c l • dvec (phiOp C.Γ (C.Pg l (cut (C.g l) x y))) δ := by
    intro l _
    rw [phiOp_smul, dvec_smul, phiOp_jump_R hΓ _ (C.rep l).a (C.rep l).b C.L (C.rep l).lam,
      dvec_add, smul_add]
    rfl
  rw [sum_congr rfl e, sum_add_distrib]
  congr 1
  · unfold A0
    rw [sum_filter_of_ne]
    intro l _ h hz
    apply h
    simp only [T0g] at hz ⊢
    rw [hz, smul_zero]
  · unfold A1
    rw [sum_filter_of_ne]
    intro l _ h hz
    apply h
    simp only [Pg] at hz ⊢
    rw [hz, smul_zero]

/-- The coarse values of a gate on `δ`. -/
noncomputable def FT (hlam : ∀ l, 0 < (C.rep l).lam) (δ : ZMod p) :
    Fin C.N → ℕ → (ZMod p → ZMod m) := fun l =>
  Classical.choose (exists_T0_values (R := ZMod m) C.Γ (C.rep l).a (C.rep l).b C.L (C.rep l).lam
    (hlam l) δ)

theorem FT_spec (hlam : ∀ l, 0 < (C.rep l).lam) (δ : ZMod p) (l : Fin C.N) (d : ℝ) :
    ∃ k, k < 2 * p ∧ dvec (phiOp C.Γ (C.T0g l d)) δ = C.FT hlam δ l k :=
  Classical.choose_spec (exists_T0_values (R := ZMod m) C.Γ (C.rep l).a (C.rep l).b C.L
    (C.rep l).lam (hlam l) δ) d

/-- The band values of a gate on `δ`. -/
noncomputable def FP (hlam : ∀ l, 0 < (C.rep l).lam) (δ : ZMod p) :
    Fin C.N → ℕ → (ZMod p → ZMod m) := fun l =>
  Classical.choose (exists_diag_values_R (R := ZMod m) C.Γ (C.g l).u (C.rep l).a (C.rep l).b C.L
    (C.rep l).lam (hlam l) δ)

theorem FP_spec (hlam : ∀ l, 0 < (C.rep l).lam) (δ : ZMod p) (l : Fin C.N) (d : ℝ) :
    ∃ k, k < C.Vn ∧ dvec (phiOp C.Γ (C.Pg l d)) δ = C.FP hlam δ l k :=
  Classical.choose_spec (exists_diag_values_R (R := ZMod m) C.Γ (C.g l).u (C.rep l).a (C.rep l).b
    C.L (C.rep l).lam (hlam l) δ) d

/-- The code space: gates with coarse classes and gates with band classes. -/
abbrev CodeM (N V p b0 b1 : ℕ) := (Fin b0 → Fin N × Fin (2 * p)) × (Fin b1 → Fin N × Fin V)

/-- The pattern of a code. -/
noncomputable def encM (hlam : ∀ l, 0 < (C.rep l).lam) (δ : ZMod p) {b0 b1 : ℕ}
    (h : CodeM C.N C.Vn p b0 b1) : ZMod p → ZMod m :=
  ∑ r, C.c (h.1 r).1 • C.FT hlam δ (h.1 r).1 (h.1 r).2 +
    ∑ r, C.c (h.2 r).1 • C.FP hlam δ (h.2 r).1 (h.2 r).2

/-- The realizable patterns. -/
noncomputable def patSetM (hlam : ∀ l, 0 < (C.rep l).lam) (δ : ZMod p) (b0 b1 : ℕ) :
    Finset (ZMod p → ZMod m) :=
  (univ : Finset (CodeM C.N C.Vn p b0 b1)).image (C.encM hlam δ)

theorem card_patSetM_le (hlam : ∀ l, 0 < (C.rep l).lam) (δ : ZMod p) (b0 b1 : ℕ) :
    (C.patSetM hlam δ b0 b1).card ≤ (C.N * (2 * p)) ^ b0 * (C.N * C.Vn) ^ b1 := by
  unfold patSetM
  refine card_image_le.trans ?_
  simp [CodeM, Fintype.card_prod, Fintype.card_fun]

theorem dvec_mem_patSetM (hΓ : C.Γ ≠ []) (hlam : ∀ l, 0 < (C.rep l).lam) (x y : BVec p)
    (δ : ZMod p) :
    dvec (phiOp C.Γ (C.Wt x y)) δ ∈
      C.patSetM hlam δ (C.A0 x y δ).card (C.A1 x y δ).card := by
  rw [C.dvec_phi_Wt hΓ]
  set kT : Fin C.N → ℕ := fun l => Classical.choose (C.FT_spec hlam δ l (cut (C.g l) x y))
  have hkT : ∀ l, kT l < 2 * p ∧
      dvec (phiOp C.Γ (C.T0g l (cut (C.g l) x y))) δ = C.FT hlam δ l (kT l) :=
    fun l => Classical.choose_spec (C.FT_spec hlam δ l (cut (C.g l) x y))
  set kP : Fin C.N → ℕ := fun l => Classical.choose (C.FP_spec hlam δ l (cut (C.g l) x y))
  have hkP : ∀ l, kP l < C.Vn ∧
      dvec (phiOp C.Γ (C.Pg l (cut (C.g l) x y))) δ = C.FP hlam δ l (kP l) :=
    fun l => Classical.choose_spec (C.FP_spec hlam δ l (cut (C.g l) x y))
  set A := C.A0 x y δ
  set B := C.A1 x y δ
  refine mem_image.mpr ⟨(fun r => ((A.equivFin.symm r : Fin C.N),
      ⟨kT (A.equivFin.symm r), (hkT _).1⟩),
    fun r => ((B.equivFin.symm r : Fin C.N), ⟨kP (B.equivFin.symm r), (hkP _).1⟩)),
    mem_univ _, ?_⟩
  unfold encM
  congr 1
  · rw [← sum_coe_sort A]
    rw [← Equiv.sum_comp A.equivFin.symm (fun l : A => C.c (l : Fin C.N) •
      dvec (phiOp C.Γ (C.T0g (l : Fin C.N) (cut (C.g (l : Fin C.N)) x y))) δ)]
    refine sum_congr rfl fun r _ => ?_
    rw [(hkT _).2]
  · rw [← sum_coe_sort B]
    rw [← Equiv.sum_comp B.equivFin.symm (fun l : B => C.c (l : Fin C.N) •
      dvec (phiOp C.Γ (C.Pg (l : Fin C.N) (cut (C.g (l : Fin C.N)) x y))) δ)]
    refine sum_congr rfl fun r _ => ?_
    rw [(hkP _).2]

end RCircM

end TP

end EpRigidity
