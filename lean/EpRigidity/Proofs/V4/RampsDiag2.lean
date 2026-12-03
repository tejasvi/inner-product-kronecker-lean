import EpRigidity.Proofs.V4.RampsDiag1

/-!
# Proposition 7.71, the count on one diagonal

Fix a circuit of ramp gates (`RCirc`), an `x`, and a cyclic diagonal `δ`, and let `I = I_δ(x)` be
a maximum set of complete positions on `δ` with pairwise disjoint stencils, `m = |I|`.

* For uniform `y`, the values of `ΦM` on `I` are independent (they depend on disjoint sets of
  coordinates of `y`), and each equals any given bit with probability at most
  `ρ = ½(1 + 2^{−2^σ})` (Lemma 7.70); so every pattern on `I` has probability at most `ρ^m`.
* If `(x, y) ∈ W` has level one, the pattern of `ΦM` on `I` is the restriction of
  `ΦW̃|_δ`, which lies in a set of at most `(p+1)^{K_δ}(NV)^{|A_δ|} ≤ 2^{B_δ}` patterns that depends
  only on `(|A_δ|, K_δ)`, where `V = 3^σ(p+2)+1` and `B_δ = |A_δ| log₂(NV) + K_δ log₂(2p)`.
* Hence `Pr_y[(x,y) ∈ W, level 1, B_δ ≤ κm − t] ≤ (p+1)² 2^{−t}` for every integer `t ≥ 0`, where
  `κ = −log₂ ρ` (`count_diag`), and `E_y[(κm − B_δ)_+; (x,y) ∈ W, level 1] ≤ 3 log₂(2p)`
  (`expect_diag`).
-/

open Finset

set_option linter.unusedSectionVars false

namespace EpRigidity

namespace TP

open Classical

variable {p : ℕ} [NeZero p]

/-- A circuit of gates with ramp representations. -/
structure RCirc (p : ℕ) where
  /-- the steps -/
  Γ : List (ZMod p)
  /-- the size -/
  N : ℕ
  /-- the gates -/
  g : Fin N → DirGate p
  /-- the perturbation bound -/
  L : ℝ
  /-- the ramp representations -/
  rep : Fin N → RampRep p

namespace RCirc

variable (C : RCirc p)

/-- The active gates. -/
noncomputable def act (x y : BVec p) : Finset (Fin C.N) := univ.filter fun l => ActiveNC (C.g l) x y

/-- `T₀` of a gate at a cut. -/
noncomputable def T0g (l : Fin C.N) (d : ℝ) : TMat p (ZMod 2) :=
  bandT0 (C.rep l).a (C.rep l).b C.L (C.rep l).lam d

/-- `P` of a gate at a cut. -/
noncomputable def Pg (l : Fin C.N) (d : ℝ) : TMat p (ZMod 2) :=
  bandP (C.g l).u (C.rep l).a (C.rep l).b C.L (C.rep l).lam d

/-- `∑_{g active} ΦT₀,g`. -/
noncomputable def V0 (x y : BVec p) : TMat p (ZMod 2) :=
  ∑ l ∈ C.act x y, phiOp C.Γ (C.T0g l (cut (C.g l) x y))

/-- `K_δ`: the number of nonzero entries of `∑ ΦT₀,g` on the diagonal `δ`. -/
noncomputable def Kd (x y : BVec p) (δ : ZMod p) : ℕ :=
  (univ.filter fun i => C.V0 x y i (i - δ) ≠ 0).card

/-- `A_δ`: the active gates with `(ΦP_g)|_δ ≠ 0`. -/
noncomputable def Ad (x y : BVec p) (δ : ZMod p) : Finset (Fin C.N) :=
  (C.act x y).filter fun l => dvec (phiOp C.Γ (C.Pg l (cut (C.g l) x y))) δ ≠ 0

/-- `V = 3^σ(p+2) + 1`. -/
def Vn : ℕ := 3 ^ C.Γ.length * (p + 2) + 1

/-- `log₂(NV)`. -/
noncomputable def lV : ℝ := Real.logb 2 (C.N * (3 ^ C.Γ.length * ((p : ℝ) + 2) + 1))

/-- `B_δ = |A_δ| log₂(NV) + K_δ log₂(2p)`. -/
noncomputable def Bd (x y : BVec p) (δ : ZMod p) : ℝ :=
  (C.Ad x y δ).card * C.lV + C.Kd x y δ * Real.logb 2 (2 * p)

end RCirc

/-- `κ_σ = −log₂ ½(1 + 2^{−2^σ})`. -/
noncomputable def kap (σ : ℕ) : ℝ := -Real.logb 2 ((1 + (2 : ℝ) ^ (-(2 : ℝ) ^ σ)) / 2)

/-- `ρ = ½(1 + 2^{−2^σ})`. -/
noncomputable def rhoS (σ : ℕ) : ℝ := (1 + (2 : ℝ) ^ (-(2 : ℝ) ^ σ)) / 2

theorem rhoS_pos (σ : ℕ) : 0 < rhoS σ := by unfold rhoS; positivity

theorem rhoS_lt_one (σ : ℕ) : rhoS σ < 1 := by
  unfold rhoS
  have : (2 : ℝ) ^ (-(2 : ℝ) ^ σ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by have := pow_pos (two_pos (α := ℝ)) σ; linarith)
  linarith

theorem rhoS_ge_half (σ : ℕ) : 1 / 2 ≤ rhoS σ := by
  unfold rhoS
  have : 0 ≤ (2 : ℝ) ^ (-(2 : ℝ) ^ σ) := by positivity
  linarith

theorem kap_eq (σ : ℕ) : kap σ = -Real.logb 2 (rhoS σ) := rfl

theorem kap_nonneg (σ : ℕ) : 0 ≤ kap σ := by
  rw [kap_eq, neg_nonneg]
  exact Real.logb_nonpos (by norm_num) (rhoS_pos σ).le (rhoS_lt_one σ).le

theorem kap_le_one (σ : ℕ) : kap σ ≤ 1 := by
  rw [kap_eq]
  have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) (rhoS_ge_half σ)
  have h2 : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
  linarith

theorem two_rpow_neg_kap_mul (σ : ℕ) (m : ℕ) : (2 : ℝ) ^ (-(kap σ * m)) = rhoS σ ^ m := by
  rw [kap_eq, neg_mul, neg_neg, Real.rpow_mul_natCast (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) (rhoS_pos σ)]

/-! ## Transfer between `y ∈ {0,1}^p` and `ỹ ∈ 𝔽₂^{ℤ_p}` -/

/-- The inverse of `y ↦ ỹ`. -/
def ytilInv (z : ZMod p → ZMod 2) : BVec p := fun k => z ((k : ℕ) : ZMod p)

theorem ytil_inv (z : ZMod p → ZMod 2) : ytil (ytilInv z) = z := by
  funext a
  simp only [ytil, ytilInv, zb, cast_ofZ]
  exact Fin.cast_val_eq_self _

theorem inv_ytil (y : BVec p) : ytilInv (ytil y) = y := by
  funext k
  simp only [ytil, ytilInv, zb, ofZ_cast]
  exact Fin.cast_val_eq_self _

theorem card_ytil (Q : (ZMod p → ZMod 2) → Prop) [DecidablePred Q] :
    (univ.filter fun y : BVec p => Q (ytil y)).card = (univ.filter Q).card := by
  refine card_nbij' ytil ytilInv ?_ ?_ ?_ ?_
  · intro y hy
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hy ⊢
    exact hy
  · intro z hz
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hz ⊢
    rw [ytil_inv]
    exact hz
  · intro y _
    exact inv_ytil y
  · intro z _
    exact ytil_inv z

theorem card_bvec : Fintype.card (BVec p) = 2 ^ p := by simp

/-- One position: `Pr[(ΦM)[i,j] = v] ≤ ρ` when `(i+O) ∩ (j+O) = ∅`. -/
theorem card_phiM_eq_le (Γ : List (ZMod p)) (hΓ : Γ ≠ []) (hD : DistinctOffsets Γ) {i j : ZMod p}
    (hdisj : Disjoint ((offsets Γ).image (i + ·)) ((offsets Γ).image (j + ·))) (v : ZMod 2) :
    ((univ.filter fun y : BVec p => phiOp Γ (Mtar y) i j = v).card : ℝ) ≤
      rhoS Γ.length * 2 ^ p := by
  have h1 := card_target_eq_one Γ hΓ hD hdisj
  have htr : ∀ w : ZMod 2, (univ.filter fun y : BVec p => phiOp Γ (Mtar y) i j = w).card =
      (univ.filter fun z : ZMod p → ZMod 2 =>
        phiOp Γ (Matrix.of fun a b => (1 + z a) * z b) i j = w).card :=
    fun w => card_ytil (fun z => phiOp Γ (Matrix.of fun a b => (1 + z a) * z b) i j = w)
  have hsum : ((univ.filter fun z : ZMod p → ZMod 2 =>
        phiOp Γ (Matrix.of fun a b => (1 + z a) * z b) i j = 1).card : ℝ) +
      (univ.filter fun z : ZMod p → ZMod 2 =>
        phiOp Γ (Matrix.of fun a b => (1 + z a) * z b) i j = 0).card = 2 ^ p := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (ZMod p → ZMod 2)))
      (fun z => phiOp Γ (Matrix.of fun a b => (1 + z a) * z b) i j = 1)
    have hne : (univ.filter fun z : ZMod p → ZMod 2 =>
        ¬ phiOp Γ (Matrix.of fun a b => (1 + z a) * z b) i j = 1) =
        univ.filter fun z => phiOp Γ (Matrix.of fun a b => (1 + z a) * z b) i j = 0 := by
      refine filter_congr fun z _ => ?_
      have : ∀ w : ZMod 2, ¬ w = 1 ↔ w = 0 := by decide
      exact this _
    rw [hne, card_univ, Fintype.card_fun, ZMod.card, ZMod.card] at this
    exact_mod_cast this
  have h2p : (0 : ℝ) < 2 ^ p := by positivity
  rw [div_eq_iff h2p.ne'] at h1
  have hr : 0 ≤ (2 : ℝ) ^ (-(2 : ℝ) ^ Γ.length) := by positivity
  rw [htr]
  have hv : ∀ w : ZMod 2, w = 0 ∨ w = 1 := by decide
  rcases hv v with rfl | rfl
  · unfold rhoS
    nlinarith
  · unfold rhoS
    nlinarith

/-! ## Independence on `I_δ(x)` -/

theorem disjoint_of_complete {Γ : List (ZMod p)} {x : BVec p} {i j : ZMod p}
    (hc : Complete Γ x i j) :
    Disjoint ((offsets Γ).image (i + ·)) ((offsets Γ).image (j + ·)) := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  obtain ⟨o, ho, rfl⟩ := mem_image.mp hz
  obtain ⟨o', ho', h⟩ := mem_image.mp hz'
  have h1 := hc.1 o ho
  have h2 := hc.2 o' ho'
  rw [h, h1] at h2
  exact absurd h2 (by decide)

theorem card_pattern_le (Γ : List (ZMod p)) (hΓ : Γ ≠ []) (hD : DistinctOffsets Γ) (x : BVec p)
    (δ : ZMod p) (v : ZMod p → ZMod 2) :
    ((univ.filter fun y : BVec p => ∀ i ∈ Iset Γ x δ, phiOp Γ (Mtar y) i (i - δ) = v i).card : ℝ) ≤
      rhoS Γ.length ^ (Iset Γ x δ).card * 2 ^ p := by
  have hv := Iset_valid Γ x δ
  have h := card_forall_le (ι := Fin p) (F := Fin 2) (Iset Γ x δ)
    (fun i => (stencil Γ i (i - δ)).image ofZ)
    (fun i hi i' hi' hne => (Finset.disjoint_image ofZ_injective).mpr (hv.2 i hi i' hi' hne))
    (fun i y => phiOp Γ (Mtar y) i (i - δ) = v i)
    (fun i _ y y' hyy => by
      have : phiOp Γ (Mtar y) i (i - δ) = phiOp Γ (Mtar y') i (i - δ) := by
        apply phiOp_congr
        intro o ho o' ho'
        have e1 : y (ofZ (i + o)) = y' (ofZ (i + o)) :=
          hyy _ (mem_image_of_mem _ (mem_union_left _ (mem_image_of_mem _ ho)))
        have e2 : y (ofZ (i - δ + o')) = y' (ofZ (i - δ + o')) :=
          hyy _ (mem_image_of_mem _ (mem_union_right _ (mem_image_of_mem _ ho')))
        simp only [Mtar, Matrix.of_apply, ytil, e1, e2]
      rw [this])
    (rhoS_pos _).le
    (fun i hi => by
      have hc : Complete Γ x i (i - δ) := (mem_filter.mp (hv.1 hi)).2
      have := card_phiM_eq_le Γ hΓ hD (disjoint_of_complete hc) (v i)
      simpa [card_bvec] using this)
  rw [card_bvec] at h
  push_cast at h
  convert h using 4

/-! ## Encoding -/

theorem dvec_add {R : Type*} [AddCommMonoid R] (X Y : TMat p R) (δ : ZMod p) :
    dvec (X + Y) δ = dvec X δ + dvec Y δ := rfl

theorem dvec_sum {R : Type*} [AddCommMonoid R] {ι : Type*} (s : Finset ι) (X : ι → TMat p R)
    (δ : ZMod p) : dvec (∑ l ∈ s, X l) δ = ∑ l ∈ s, dvec (X l) δ := by
  funext i
  simp only [dvec, Matrix.sum_apply, Finset.sum_apply]

namespace RCirc

variable (C : RCirc p)

/-- The values of `(ΦP_g)|_δ` as a function of the cut, for each gate. -/
noncomputable def FnD (hlam : ∀ l, 0 < (C.rep l).lam) (δ : ZMod p) :
    Fin C.N → ℕ → (ZMod p → ZMod 2) := fun l =>
  Classical.choose (exists_diag_values C.Γ (C.g l).u (C.rep l).a (C.rep l).b C.L (C.rep l).lam
    (hlam l) δ)

theorem FnD_spec (hlam : ∀ l, 0 < (C.rep l).lam) (δ : ZMod p) (l : Fin C.N) (d : ℝ) :
    ∃ k, k < C.Vn ∧ dvec (phiOp C.Γ (C.Pg l d)) δ = C.FnD hlam δ l k :=
  Classical.choose_spec (exists_diag_values C.Γ (C.g l).u (C.rep l).a (C.rep l).b C.L
    (C.rep l).lam (hlam l) δ) d

theorem dvec_phi_Wt (hΓ : C.Γ ≠ []) (x y : BVec p) (δ : ZMod p) :
    dvec (phiOp C.Γ (Wt C.g x y)) δ = dvec (C.V0 x y) δ +
      ∑ l ∈ C.Ad x y δ, dvec (phiOp C.Γ (C.Pg l (cut (C.g l) x y))) δ := by
  have h1 : phiOp C.Γ (Wt C.g x y) = C.V0 x y +
      ∑ l ∈ C.act x y, phiOp C.Γ (C.Pg l (cut (C.g l) x y)) := by
    unfold Wt V0
    rw [phiOp_sum, ← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    exact phiOp_jump hΓ _ _ _ _ _ _
  rw [h1, dvec_add, dvec_sum]
  congr 1
  unfold Ad
  rw [sum_filter_of_ne]
  intro l _ h
  exact h

theorem dvec_mem_patSet (hΓ : C.Γ ≠ []) (hlam : ∀ l, 0 < (C.rep l).lam) (x y : BVec p)
    (δ : ZMod p) :
    dvec (phiOp C.Γ (Wt C.g x y)) δ ∈
      patSet C.Vn (C.Ad x y δ).card (C.Kd x y δ) (C.FnD hlam δ) := by
  rw [C.dvec_phi_Wt hΓ]
  set kf : Fin C.N → ℕ := fun l => Classical.choose (C.FnD_spec hlam δ l (cut (C.g l) x y))
  have hkf : ∀ l, kf l < C.Vn ∧
      dvec (phiOp C.Γ (C.Pg l (cut (C.g l) x y))) δ = C.FnD hlam δ l (kf l) :=
    fun l => Classical.choose_spec (C.FnD_spec hlam δ l (cut (C.g l) x y))
  have hsum : ∑ l ∈ C.Ad x y δ, dvec (phiOp C.Γ (C.Pg l (cut (C.g l) x y))) δ =
      ∑ l ∈ C.Ad x y δ, C.FnD hlam δ l (kf l) := sum_congr rfl fun l _ => (hkf l).2
  rw [hsum]
  have hK : (univ.filter fun i => dvec (C.V0 x y) δ i ≠ 0).card = C.Kd x y δ := rfl
  rw [← hK]
  exact mem_patSet (C.FnD hlam δ) _ _ kf fun l _ => (hkf l).1

end RCirc

/-! ## The count on one diagonal -/

theorem pow_le_two_rpow {X : ℝ} (hX : 0 ≤ X) (b : ℕ) :
    X ^ b ≤ (2 : ℝ) ^ ((b : ℝ) * Real.logb 2 X) := by
  rcases hX.eq_or_lt with h | h
  · subst h
    rcases Nat.eq_zero_or_pos b with hb | hb
    · simp [hb]
    · rw [zero_pow hb.ne']
      positivity
  · rw [mul_comm, Real.rpow_mul_natCast (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) h]

theorem two_rpow_neg_nat (t : ℕ) : (2 : ℝ) ^ (-(t : ℝ)) = (1 / 2 : ℝ) ^ t := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]

theorem lV_nonneg (C : RCirc p) : 0 ≤ C.lV := by
  unfold RCirc.lV
  rcases Nat.eq_zero_or_pos C.N with h | h
  · simp [h]
  · apply Real.logb_nonneg (by norm_num)
    have : (1 : ℝ) ≤ C.N := by exact_mod_cast h
    have : (1 : ℝ) ≤ 3 ^ C.Γ.length * ((p : ℝ) + 2) + 1 := by
      have : (0 : ℝ) ≤ 3 ^ C.Γ.length * ((p : ℝ) + 2) := by positivity
      linarith
    nlinarith

theorem one_le_lV (C : RCirc p) (hN : 0 < C.N) : 1 ≤ C.lV := by
  unfold RCirc.lV
  have h22 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  rw [← h22]
  apply Real.logb_le_logb_of_le (by norm_num) (by norm_num)
  have h1 : (1 : ℝ) ≤ C.N := by exact_mod_cast hN
  have h2 : (2 : ℝ) ≤ 3 ^ C.Γ.length * ((p : ℝ) + 2) + 1 := by
    have : (1 : ℝ) ≤ 3 ^ C.Γ.length := one_le_pow₀ (by norm_num)
    have : (2 : ℝ) ≤ (p : ℝ) + 2 := by linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
    nlinarith
  nlinarith

theorem card_univ_zmod : (univ : Finset (ZMod p)).card = p := by
  rw [card_univ, ZMod.card]

/-- **The count on one diagonal.** -/
theorem count_diag (hM2 : nc_thm_M2) {q : ℕ} (hq : 3 ≤ q) (C : RCirc p) (hΓ : C.Γ ≠ [])
    (hD : DistinctOffsets C.Γ) (hlam : ∀ l, 0 < (C.rep l).lam) (hp3 : 3 ≤ p) {α : ZMod 2}
    {W : Set (BVec p × BVec p)} (hW : SwapClosed W)
    (hC : ∀ x y, (x, y) ∈ W → (parL C.g x y = α ↔ IPq q x y)) (x : BVec p) (δ : ZMod p)
    (t : ℕ) :
    ((univ.filter fun y : BVec p => ((x, y) ∈ W ∧ OnLevel q 1 x y) ∧
        C.Bd x y δ ≤ kap C.Γ.length * (Iset C.Γ x δ).card - t).card : ℝ) ≤
      (p + 1) ^ 2 * (1 / 2 : ℝ) ^ t * 2 ^ p := by
  set I := Iset C.Γ x δ with hIdef
  set m := I.card with hmdef
  set σ := C.Γ.length with hσdef
  set restrict : (ZMod p → ZMod 2) → (ZMod p → ZMod 2) := fun w i => if i ∈ I then w i else 0
  set Zy : BVec p → (ZMod p → ZMod 2) := fun y => restrict (dvec (phiOp C.Γ (Mtar y)) δ)
  set l2p := Real.logb 2 (2 * p) with hl2pdef
  set cost : ℕ × ℕ → ℝ := fun c => c.1 * C.lV + c.2 * l2p with hcostdef
  set codes := (range (p + 1) ×ˢ range (p + 1)).filter fun c => cost c ≤ kap σ * m - t
  set S : ℕ × ℕ → Finset (ZMod p → ZMod 2) :=
    fun c => (patSet C.Vn c.1 c.2 (C.FnD hlam δ)).image restrict
  have hpr : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hl2p : 0 ≤ l2p := Real.logb_nonneg (by norm_num) (by linarith)
  have hlV := lV_nonneg C
  have hmp : m ≤ p := by
    have := card_le_univ I
    rwa [ZMod.card] at this
  have hkap1 := kap_le_one σ
  have hkap0 := kap_nonneg σ
  have hsub : (univ.filter fun y : BVec p => ((x, y) ∈ W ∧ OnLevel q 1 x y) ∧
      C.Bd x y δ ≤ kap σ * m - t) ⊆ codes.biUnion fun c => univ.filter fun y => Zy y ∈ S c := by
    intro y hy
    obtain ⟨⟨hyW, hylev⟩, hB⟩ := (mem_filter.mp hy).2
    refine mem_biUnion.mpr ⟨((C.Ad x y δ).card, C.Kd x y δ), ?_, ?_⟩
    · refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr ?_⟩, hB⟩
      · rcases Nat.eq_zero_or_pos C.N with hN | hN
        · have : (C.Ad x y δ).card = 0 := by
            apply Finset.card_eq_zero.mpr
            apply Finset.eq_empty_of_forall_notMem
            intro l
            exact absurd l.2 (by omega)
          omega
        · have h1 := one_le_lV C hN
          have hK0 : 0 ≤ (C.Kd x y δ : ℝ) * l2p := by positivity
          have hB' : ((C.Ad x y δ).card : ℝ) * C.lV + (C.Kd x y δ : ℝ) * l2p ≤ kap σ * m - t := hB
          have hm' : (m : ℝ) ≤ p := by exact_mod_cast hmp
          have hA0 : (0 : ℝ) ≤ (C.Ad x y δ).card := Nat.cast_nonneg _
          have : ((C.Ad x y δ).card : ℝ) ≤ p := by
            have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
            nlinarith
          have : (C.Ad x y δ).card ≤ p := by exact_mod_cast this
          omega
      · have := card_le_univ (univ.filter fun i => C.V0 x y i (i - δ) ≠ 0)
        rw [ZMod.card] at this
        unfold RCirc.Kd
        omega
    · refine mem_filter.mpr ⟨mem_univ _, mem_image.mpr ⟨_, C.dvec_mem_patSet hΓ hlam x y δ, ?_⟩⟩
      funext i
      simp only [restrict, Zy]
      split_ifs with hi
      · have hc : Complete C.Γ x i (i - δ) := (mem_filter.mp ((Iset_valid C.Γ x δ).1 hi)).2
        simp only [dvec]
        exact phiOp_Wt_eq hM2 hq hW hC hyW hylev C.Γ hc
      · rfl
  have hcode : ∀ c ∈ codes, ((univ.filter fun y => Zy y ∈ S c).card : ℝ) ≤
      (1 / 2 : ℝ) ^ t * 2 ^ p := by
    intro c hc
    have hcost : cost c ≤ kap σ * m - t := (mem_filter.mp hc).2
    have h1 : ((univ.filter fun y => Zy y ∈ S c).card : ℝ) ≤
        ∑ v ∈ S c, ((univ.filter fun y => Zy y = v).card : ℝ) := by
      have hsub' : (univ.filter fun y => Zy y ∈ S c) ⊆
          (S c).biUnion fun v => univ.filter fun y => Zy y = v := by
        intro y hy
        exact mem_biUnion.mpr ⟨Zy y, (mem_filter.mp hy).2, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
      exact_mod_cast (card_le_card hsub').trans card_biUnion_le
    have h2 : ∀ v, ((univ.filter fun y => Zy y = v).card : ℝ) ≤ rhoS σ ^ m * 2 ^ p := by
      intro v
      refine le_trans ?_ (card_pattern_le C.Γ hΓ hD x δ v)
      have hsub2 : (univ.filter fun y => Zy y = v) ⊆ (univ.filter fun y : BVec p =>
          ∀ i ∈ Iset C.Γ x δ, phiOp C.Γ (Mtar y) i (i - δ) = v i) := by
        intro y hy
        refine mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
        have := congrFun (mem_filter.mp hy).2 i
        simp only [Zy, restrict, dvec] at this
        rw [if_pos (show i ∈ I from hi)] at this
        exact this
      exact_mod_cast card_le_card hsub2
    have h3 : ((S c).card : ℝ) ≤ (2 : ℝ) ^ (cost c) := by
      have hc1 : ((S c).card : ℝ) ≤ ((p + 1) ^ c.2 * (C.N * C.Vn) ^ c.1 : ℕ) := by
        exact_mod_cast card_image_le.trans (card_patSet_le C.Vn c.1 c.2 (C.FnD hlam δ))
      refine hc1.trans ?_
      push_cast
      have e1 : ((p : ℝ) + 1) ^ c.2 ≤ (2 : ℝ) ^ ((c.2 : ℝ) * l2p) := by
        calc ((p : ℝ) + 1) ^ c.2 ≤ (2 * (p : ℝ)) ^ c.2 := by
              apply pow_le_pow_left₀ (by positivity)
              linarith
          _ ≤ _ := pow_le_two_rpow (by positivity) c.2
      have e2 : ((C.N : ℝ) * (C.Vn : ℝ)) ^ c.1 ≤ (2 : ℝ) ^ ((c.1 : ℝ) * C.lV) := by
        have hV : (C.Vn : ℝ) = 3 ^ C.Γ.length * ((p : ℝ) + 2) + 1 := by
          simp only [RCirc.Vn]
          push_cast
          ring
        rw [hV]
        exact pow_le_two_rpow (by positivity) c.1
      have hV' : ((C.Vn : ℕ) : ℝ) = (C.Vn : ℝ) := rfl
      calc ((p : ℝ) + 1) ^ c.2 * ((C.N : ℝ) * (C.Vn : ℝ)) ^ c.1 ≤
            (2 : ℝ) ^ ((c.2 : ℝ) * l2p) * (2 : ℝ) ^ ((c.1 : ℝ) * C.lV) :=
            mul_le_mul e1 e2 (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (cost c) := by
            rw [← Real.rpow_add (by norm_num)]
            simp only [cost]
            ring_nf
    have h4 : (2 : ℝ) ^ (cost c) * rhoS σ ^ m ≤ (1 / 2 : ℝ) ^ t := by
      rw [← two_rpow_neg_kap_mul, ← Real.rpow_add (by norm_num), ← two_rpow_neg_nat]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc ((univ.filter fun y => Zy y ∈ S c).card : ℝ) ≤
          ∑ v ∈ S c, ((univ.filter fun y => Zy y = v).card : ℝ) := h1
      _ ≤ ∑ _v ∈ S c, rhoS σ ^ m * 2 ^ p := sum_le_sum fun v _ => h2 v
      _ = (S c).card * (rhoS σ ^ m * 2 ^ p) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (cost c) * (rhoS σ ^ m * 2 ^ p) := by
          apply mul_le_mul_of_nonneg_right h3
          have := rhoS_pos σ
          positivity
      _ = ((2 : ℝ) ^ (cost c) * rhoS σ ^ m) * 2 ^ p := by ring
      _ ≤ (1 / 2 : ℝ) ^ t * 2 ^ p := mul_le_mul_of_nonneg_right h4 (by positivity)
  have hcodes : (codes.card : ℝ) ≤ (p + 1) ^ 2 := by
    have : codes.card ≤ (p + 1) ^ 2 := by
      calc codes.card ≤ (range (p + 1) ×ˢ range (p + 1)).card := card_filter_le _ _
        _ = (p + 1) ^ 2 := by rw [card_product, card_range, sq]
    exact_mod_cast this
  calc _ ≤ ((codes.biUnion fun c => univ.filter fun y => Zy y ∈ S c).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ c ∈ codes, ((univ.filter fun y => Zy y ∈ S c).card : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ _c ∈ codes, (1 / 2 : ℝ) ^ t * 2 ^ p := sum_le_sum hcode
    _ = codes.card * ((1 / 2 : ℝ) ^ t * 2 ^ p) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (p + 1) ^ 2 * ((1 / 2 : ℝ) ^ t * 2 ^ p) :=
        mul_le_mul_of_nonneg_right hcodes (by positivity)
    _ = _ := by ring

end TP

end EpRigidity
