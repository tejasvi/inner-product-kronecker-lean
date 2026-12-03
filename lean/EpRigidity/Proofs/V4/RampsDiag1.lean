import EpRigidity.Proofs.V4.RampsTarget
import EpRigidity.Proofs.V4.RampsBand
import EpRigidity.Proofs.V4.RampsCount
import EpRigidity.Proofs.V3.DTSwap

/-!
# Proposition 7.71, deterministic part

For a `MOD₂ ∘ THR` circuit on `ℤ_p` and an input `(x, y)`:

* `Wt g x y = ∑_{g active} T^{d_g}_{u_g}` (on the whole torus). By the swap formula and the
  level-one identity, `Wt` agrees with `M[i,j] = (1 + y_i) y_j` on `x̄ × x` whenever `C = IP_q` at
  `(x, y)` and at all its swaps and `(x, y)` has level one (`Wt_eq_M`); hence `ΦWt = ΦM` at every
  complete position (`phiOp_Wt_eq`).
* `Φ T^d_u = Φ T₀ + Φ P` (the constant `ξ₀J` is annihilated), so on every cyclic diagonal `δ`,
  `ΦWt|_δ = (∑_{g active} ΦT₀,g)|_δ + ∑_{g ∈ A_δ} (ΦP_g)|_δ`.
* For a ramp gate, `(ΦP)|_δ` depends on `P` only on the `3^σ` diagonals `δ + (α−β)·s`, so as a
  function of the cut it takes at most `3^σ(p+2)+1` values (`exists_diag_values`).
* For a cyclic diagonal `δ`, `Iset Γ x δ` is a maximum set of complete positions on `δ` with
  pairwise disjoint stencils; it has at least `n_δ/|O|²` elements (`card_Cset_le`).
* The restriction `ΦWt|_δ` lies in the image of a code space of size
  `(p+1)^{K_δ} (N(3^σ(p+2)+1))^{|A_δ|}` (`dvec_mem_patSet`).
-/

open Finset

set_option linter.unusedSectionVars false

namespace EpRigidity

namespace TP

open Classical

variable {p : ℕ} [NeZero p]

/-! ## The swap identity on the torus -/

/-- `W̃ = ∑_{g active} T^{d_g}_{u_g}` on the torus. -/
noncomputable def Wt {N : ℕ} (g : Fin N → DirGate p) (x y : BVec p) : TMat p (ZMod 2) :=
  ∑ l ∈ univ.filter (fun l => ActiveNC (g l) x y), jumpTorus (g l).u (cut (g l) x y)

/-- `ỹ(a) = y_{a}` over `𝔽₂`. -/
def ytil (y : BVec p) : ZMod p → ZMod 2 := fun a => zb (y (ofZ a))

/-- The target `M[a,b] = (1 + y_a) y_b`. -/
def Mtar (y : BVec p) : TMat p (ZMod 2) := Matrix.of fun a b => (1 + ytil y a) * ytil y b

theorem cut_eq_DT {k : ℕ} (g : DirGate k) (x y : BVec k) : cut g x y = DT.cut g x y := rfl

theorem le_rho {k : ℕ} (u : Fin k → ℝ) (i j : Fin k) : u i - u j ≤ rho univ u := by
  have hne : (univ : Finset (Fin k)).Nonempty := ⟨i, mem_univ _⟩
  rw [rho, dif_pos hne]
  have := le_sup' u (mem_univ i)
  have := inf'_le u (mem_univ j)
  linarith

theorem jump_sum_eq {N : ℕ} (g : Fin N → DirGate p) (x y : BVec p) {i j : Fin p} (hi : x i = 0)
    (hj : x j = 1) :
    parL g (bswap x i j) y - parL g x y =
      ∑ l ∈ univ.filter (fun l => ActiveNC (g l) x y),
        ((if cut (g l) x y ≤ (g l).u i - (g l).u j then 1 else 0) -
          (if cut (g l) x y ≤ 0 then 1 else 0) : ZMod 2) := by
  unfold parL
  rw [← sum_sub_distrib]
  have hterm : ∀ l, ((if (g l).fires (bswap x i j) y then 1 else 0) -
      (if (g l).fires x y then 1 else 0) : ZMod 2) =
      (if cut (g l) x y ≤ (g l).u i - (g l).u j then 1 else 0) -
        (if cut (g l) x y ≤ 0 then 1 else 0) := by
    intro l
    have e1 := DT.fires_bswap_iff (g l) (y := y) hi hj
    have e2 := DT.fires_iff_cut (g l) x y
    rw [← cut_eq_DT] at e1 e2
    by_cases h1 : (g l).fires (bswap x i j) y <;> by_cases h2 : (g l).fires x y
    · rw [if_pos h1, if_pos h2, if_pos (e1.mp h1), if_pos (e2.mp h2)]
    · rw [if_pos h1, if_neg h2, if_pos (e1.mp h1), if_neg (fun h => h2 (e2.mpr h))]
    · rw [if_neg h1, if_pos h2, if_neg (fun h => h1 (e1.mpr h)), if_pos (e2.mp h2)]
    · rw [if_neg h1, if_neg h2, if_neg (fun h => h1 (e1.mpr h)), if_neg (fun h => h2 (e2.mpr h))]
  simp_rw [hterm]
  symm
  apply sum_filter_of_ne
  intro l _ hne
  by_contra hact
  apply hne
  unfold ActiveNC at hact
  have hr := le_rho (g l).u i j
  have hr' := le_rho (g l).u j i
  rcases not_and_or.mp hact with h | h
  · push Not at h
    rw [if_pos (by linarith), if_pos (by linarith), sub_self]
  · push Not at h
    rw [if_neg (by linarith), if_neg (by linarith), sub_self]

theorem Wt_apply {N : ℕ} (g : Fin N → DirGate p) (x y : BVec p) (a b : ZMod p) :
    Wt g x y a b = ∑ l ∈ univ.filter (fun l => ActiveNC (g l) x y),
      ((if cut (g l) x y ≤ (g l).u (ofZ a) - (g l).u (ofZ b) then 1 else 0) -
        (if cut (g l) x y ≤ 0 then 1 else 0) : ZMod 2) := by
  unfold Wt
  rw [Matrix.sum_apply]
  rfl

theorem Wt_eq_M (hM2 : nc_thm_M2) {q N : ℕ} (hq : 3 ≤ q) {g : Fin N → DirGate p} {α : ZMod 2}
    {W : Set (BVec p × BVec p)} (hW : SwapClosed W)
    (hC : ∀ x y, (x, y) ∈ W → (parL g x y = α ↔ IPq q x y))
    {x y : BVec p} (hxy : (x, y) ∈ W) (hlev : OnLevel q 1 x y) {a b : ZMod p}
    (ha : x (ofZ a) = 0) (hb : x (ofZ b) = 1) : Wt g x y a b = Mtar y a b := by
  rw [Wt_apply, ← jump_sum_eq g x y ha hb]
  have h := (hM2 q p N g α x y (hC x y hxy)
    (fun i j hi hj => hC _ _ (hW x y hxy i j hi hj))).1 hq hlev (ofZ a) (ofZ b) ha hb
  rw [h]
  rfl

/-- `ΦW̃ = ΦM` at complete positions. -/
theorem phiOp_Wt_eq (hM2 : nc_thm_M2) {q N : ℕ} (hq : 3 ≤ q) {g : Fin N → DirGate p}
    {α : ZMod 2} {W : Set (BVec p × BVec p)} (hW : SwapClosed W)
    (hC : ∀ x y, (x, y) ∈ W → (parL g x y = α ↔ IPq q x y))
    {x y : BVec p} (hxy : (x, y) ∈ W) (hlev : OnLevel q 1 x y) (Γ : List (ZMod p))
    {i j : ZMod p} (hc : Complete Γ x i j) :
    phiOp Γ (Wt g x y) i j = phiOp Γ (Mtar y) i j :=
  phiOp_congr Γ fun o ho o' ho' =>
    Wt_eq_M hM2 hq hW hC hxy hlev (hc.1 o ho) (hc.2 o' ho')

/-! ## The decomposition `Φ T^d_u = Φ T₀ + Φ P` -/

theorem phiOp_jump {Γ : List (ZMod p)} (hΓ : Γ ≠ []) (u : Fin p → ℝ) (a b : ZMod p)
    (L lam d : ℝ) :
    phiOp Γ (jumpTorus (R := ZMod 2) u d) =
      phiOp Γ (bandT0 a b L lam d) + phiOp Γ (bandP u a b L lam d) := by
  have h : (jumpTorus (R := ZMod 2) u d) = bandT0 a b L lam d + bandP u a b L lam d +
      Matrix.of fun _ _ => ((if d / lam + 2 * L ≤ 0 then 1 else 0) - (if d ≤ 0 then 1 else 0) +
        (0 : ZMod 2)) := by
    refine Matrix.ext fun i j => ?_
    simp only [jumpTorus, bandT0, bandP, Matrix.add_apply, Matrix.of_apply]
    ring
  rw [h, phiOp_add, phiOp_add,
    phiOp_additive hΓ (fun _ => (if d / lam + 2 * L ≤ 0 then 1 else 0) -
      (if d ≤ 0 then 1 else 0)) (fun _ => 0), add_zero]

/-! ## Diagonals -/

/-- The restriction of a matrix to the cyclic diagonal `δ`, as a vector indexed by rows. -/
def dvec {R : Type*} (X : TMat p R) (δ : ZMod p) : ZMod p → R := fun i => X i (i - δ)

theorem exists_diag_values (Γ : List (ZMod p)) (u : Fin p → ℝ) (a b : ZMod p) (L lam : ℝ)
    (hlam : 0 < lam) (δ : ZMod p) :
    ∃ Fn : ℕ → (ZMod p → ZMod 2), ∀ d : ℝ, ∃ k, k < 3 ^ Γ.length * (p + 2) + 1 ∧
      dvec (phiOp Γ (bandP (R := ZMod 2) u a b L lam d)) δ = Fn k := by
  set BB := (diagShifts Γ).biUnion fun e => bandBreaks u a L lam (δ + e)
  have hBB : BB.card ≤ 3 ^ Γ.length * (p + 2) := by
    calc BB.card ≤ ∑ e ∈ diagShifts Γ, (bandBreaks u a L lam (δ + e)).card := card_biUnion_le
      _ ≤ ∑ _e ∈ diagShifts Γ, (p + 2) := sum_le_sum fun e _ => card_bandBreaks u a L lam _
      _ = (diagShifts Γ).card * (p + 2) := by rw [sum_const, smul_eq_mul]
      _ ≤ 3 ^ Γ.length * (p + 2) := Nat.mul_le_mul_right _ (card_diagShifts Γ)
  obtain ⟨Fn, hFn⟩ := exists_factor_rank
    (fun d => dvec (phiOp Γ (bandP (R := ZMod 2) u a b L lam d)) δ) BB (by
      intro d d' hdd hB
      funext i
      unfold dvec
      apply phiOp_congr_diag
      intro a' b' hab
      have hdiag : a' - b' = δ + (a' - b' - (i - (i - δ))) := by ring
      refine bandP_const hlam hdd (fun β hβ => hB β ?_) hdiag.symm.symm
      exact mem_biUnion.mpr ⟨_, hab, hβ⟩)
  refine ⟨Fn, fun d => ⟨(BB.filter fun β => β < d).card, ?_, hFn d⟩⟩
  have := card_le_card (filter_subset (fun β => β < d) BB)
  omega

/-! ## Complete positions with disjoint stencils -/

/-- The complete positions `(i, i − δ)` on the diagonal `δ`, by their rows. -/
noncomputable def Cset (Γ : List (ZMod p)) (x : BVec p) (δ : ZMod p) : Finset (ZMod p) :=
  univ.filter fun i => Complete Γ x i (i - δ)

/-- A set of complete positions on `δ` with pairwise disjoint stencils. -/
def ValidI (Γ : List (ZMod p)) (x : BVec p) (δ : ZMod p) (I : Finset (ZMod p)) : Prop :=
  I ⊆ Cset Γ x δ ∧ ∀ i ∈ I, ∀ i' ∈ I, i ≠ i' →
    Disjoint (stencil Γ i (i - δ)) (stencil Γ i' (i' - δ))

theorem exists_Iset (Γ : List (ZMod p)) (x : BVec p) (δ : ZMod p) :
    ∃ I, ValidI Γ x δ I ∧ ∀ I', ValidI Γ x δ I' → I'.card ≤ I.card := by
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image
    ((univ : Finset (Finset (ZMod p))).filter fun I => ValidI Γ x δ I) card
    ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp [ValidI]⟩⟩
  exact ⟨I, (mem_filter.mp hI).2, fun I' hI' => hmax I' (mem_filter.mpr ⟨mem_univ _, hI'⟩)⟩

/-- A maximum set of complete positions on `δ` with pairwise disjoint stencils. -/
noncomputable def Iset (Γ : List (ZMod p)) (x : BVec p) (δ : ZMod p) : Finset (ZMod p) :=
  Classical.choose (exists_Iset Γ x δ)

theorem Iset_valid (Γ : List (ZMod p)) (x : BVec p) (δ : ZMod p) : ValidI Γ x δ (Iset Γ x δ) :=
  (Classical.choose_spec (exists_Iset Γ x δ)).1

/-- The differences `O − O`. -/
noncomputable def offDiff (Γ : List (ZMod p)) : Finset (ZMod p) :=
  (offsets Γ ×ˢ offsets Γ).image fun oo => oo.1 - oo.2

theorem card_offDiff (Γ : List (ZMod p)) : (offDiff Γ).card ≤ (offsets Γ).card ^ 2 := by
  unfold offDiff
  refine card_image_le.trans ?_
  rw [card_product, sq]

theorem zero_mem_offsets (Γ : List (ZMod p)) : (0 : ZMod p) ∈ offsets Γ := by
  refine mem_offsets.mpr ⟨fun _ => 0, ?_⟩
  simp [off]

theorem sub_mem_offDiff {Γ : List (ZMod p)} {x : BVec p} {δ i i' : ZMod p}
    (hi : Complete Γ x i (i - δ)) (hi' : Complete Γ x i' (i' - δ))
    (h : ¬ Disjoint (stencil Γ i (i - δ)) (stencil Γ i' (i' - δ))) : i - i' ∈ offDiff Γ := by
  rw [Finset.not_disjoint_iff] at h
  obtain ⟨z, hz, hz'⟩ := h
  simp only [stencil, mem_union, mem_image] at hz hz'
  have key : ∀ o ∈ offsets Γ, ∀ o' ∈ offsets Γ, i - i' = o' - o → i - i' ∈ offDiff Γ :=
    fun o ho o' ho' h => mem_image.mpr ⟨(o', o), mem_product.mpr ⟨ho', ho⟩, h.symm⟩
  rcases hz with ⟨o, ho, rfl⟩ | ⟨o, ho, rfl⟩ <;> rcases hz' with ⟨o', ho', h'⟩ | ⟨o', ho', h'⟩
  · exact key o ho o' ho' (by rw [← sub_eq_zero]; rw [← sub_eq_zero] at h'; linear_combination -h')
  · exfalso
    have h1 := hi.1 o ho
    have h2 := hi'.2 o' ho'
    rw [h'] at h2
    rw [h1] at h2
    exact absurd h2 (by decide)
  · exfalso
    have h1 := hi.2 o ho
    have h2 := hi'.1 o' ho'
    rw [h'] at h2
    rw [h1] at h2
    exact absurd h2 (by decide)
  · exact key o ho o' ho' (by rw [← sub_eq_zero]; rw [← sub_eq_zero] at h'; linear_combination -h')

/-- `n_δ ≤ |I_δ| · |O|²`. -/
theorem card_Cset_le (Γ : List (ZMod p)) (x : BVec p) (δ : ZMod p) :
    (Cset Γ x δ).card ≤ (Iset Γ x δ).card * (offsets Γ).card ^ 2 := by
  have hv := Iset_valid Γ x δ
  have hmax : ∀ I', ValidI Γ x δ I' → I'.card ≤ (Iset Γ x δ).card :=
    (Classical.choose_spec (exists_Iset Γ x δ)).2
  have hsub : Cset Γ x δ ⊆ (Iset Γ x δ).biUnion fun i' => (offDiff Γ).image (i' + ·) := by
    intro i hi
    have hiC : Complete Γ x i (i - δ) := (mem_filter.mp hi).2
    by_cases hin : ∃ i' ∈ Iset Γ x δ, ¬ Disjoint (stencil Γ i (i - δ)) (stencil Γ i' (i' - δ))
    · obtain ⟨i', hi', hnd⟩ := hin
      have hi'C : Complete Γ x i' (i' - δ) := (mem_filter.mp (hv.1 hi')).2
      refine mem_biUnion.mpr ⟨i', hi', mem_image.mpr ⟨i - i', sub_mem_offDiff hiC hi'C hnd, ?_⟩⟩
      ring
    · exfalso
      push Not at hin
      have hiI : i ∉ Iset Γ x δ := by
        intro hiI
        have := hin i hiI
        rw [disjoint_self_iff_empty] at this
        have hm : i ∈ stencil Γ i (i - δ) :=
          mem_union_left _ (mem_image.mpr ⟨0, zero_mem_offsets Γ, add_zero i⟩)
        rw [this] at hm
        exact absurd hm (Finset.notMem_empty i)
      have hval : ValidI Γ x δ (insert i (Iset Γ x δ)) := by
        refine ⟨insert_subset hi hv.1, fun a ha b hb hab => ?_⟩
        rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
        · exact absurd rfl hab
        · exact hin b hb'
        · exact (hin a ha').symm
        · exact hv.2 a ha' b hb' hab
      have := hmax _ hval
      rw [card_insert_of_notMem hiI] at this
      omega
  calc (Cset Γ x δ).card ≤ _ := card_le_card hsub
    _ ≤ ∑ i' ∈ Iset Γ x δ, ((offDiff Γ).image (i' + ·)).card := card_biUnion_le
    _ ≤ ∑ _i' ∈ Iset Γ x δ, (offsets Γ).card ^ 2 :=
        sum_le_sum fun i' _ => card_image_le.trans (card_offDiff Γ)
    _ = _ := by rw [sum_const, smul_eq_mul]

/-! ## Encoding the restriction of `ΦW̃` to a diagonal -/

theorem tnnz_sum_le {R : Type*} [AddCommMonoid R] {ι : Type*} (s : Finset ι) (X : ι → TMat p R) :
    tnnz (∑ l ∈ s, X l) ≤ ∑ l ∈ s, tnnz (X l) := by
  induction s using Finset.induction_on with
  | empty => simp [tnnz]
  | insert l s hl ih =>
    rw [sum_insert hl, sum_insert hl]
    refine le_trans ?_ (Nat.add_le_add_left ih _)
    unfold tnnz
    refine le_trans (card_le_card fun ij hij => ?_) (card_union_le _ _)
    have h := (mem_filter.mp hij).2
    simp only [Matrix.add_apply] at h
    rw [mem_union]
    by_contra hc
    push Not at hc
    apply h
    have h1 : X l ij.1 ij.2 = 0 := by
      by_contra h'
      exact hc.1 (mem_filter.mpr ⟨mem_univ _, h'⟩)
    have h2 : (∑ l ∈ s, X l) ij.1 ij.2 = 0 := by
      by_contra h'
      exact hc.2 (mem_filter.mpr ⟨mem_univ _, h'⟩)
    rw [h1, h2, add_zero]

theorem sum_diag_card {R : Type*} [AddCommMonoid R] (X : TMat p R) :
    ∑ δ : ZMod p, (univ.filter fun i => X i (i - δ) ≠ 0).card = tnnz X := by
  unfold tnnz
  rw [← card_sigma]
  refine card_bij (fun di _ => (di.2, di.2 - di.1)) ?_ ?_ ?_
  · intro di hdi
    simp only [mem_sigma, mem_univ, mem_filter, true_and] at hdi ⊢
    exact hdi
  · intro a _ b _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have : a.1 = b.1 := by
      have := h2
      rw [h1] at this
      linear_combination -this
    exact Sigma.ext this (heq_of_eq h1)
  · intro ij hij
    refine ⟨⟨ij.1 - ij.2, ij.1⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_univ, mem_filter, true_and] at hij ⊢
      rw [show ij.1 - (ij.1 - ij.2) = ij.2 by ring]
      exact hij
    · simp

/-- The code space for a diagonal: a support of size `K` and `b` gates with one of `V` values. -/
abbrev CodeSp (p N V b K : ℕ) := (Fin K → Option (ZMod p)) × (Fin b → Fin N × Fin V)

theorem card_CodeSp (p N V b K : ℕ) [NeZero p] :
    Fintype.card (CodeSp p N V b K) = (p + 1) ^ K * (N * V) ^ b := by
  simp [CodeSp, Fintype.card_prod, Fintype.card_fun, Fintype.card_option, ZMod.card]

/-- The pattern of a code. -/
noncomputable def encode {N V b K : ℕ} (Fn : Fin N → ℕ → (ZMod p → ZMod 2))
    (c : CodeSp p N V b K) : ZMod p → ZMod 2 :=
  (fun i => if ∃ r, c.1 r = some i then 1 else 0) + ∑ r, Fn (c.2 r).1 (c.2 r).2

/-- The realizable patterns with `b` gates and support size `K`. -/
noncomputable def patSet {N : ℕ} (V b K : ℕ) (Fn : Fin N → ℕ → (ZMod p → ZMod 2)) :
    Finset (ZMod p → ZMod 2) :=
  (univ : Finset (CodeSp p N V b K)).image (encode Fn)

theorem card_patSet_le {N : ℕ} (V b K : ℕ) (Fn : Fin N → ℕ → (ZMod p → ZMod 2)) :
    (patSet V b K Fn).card ≤ (p + 1) ^ K * (N * V) ^ b := by
  unfold patSet
  refine card_image_le.trans ?_
  rw [card_univ, card_CodeSp]

theorem zmod2_eq_one_of_ne {z : ZMod 2} (h : z ≠ 0) : z = 1 := by
  revert z
  decide

/-- A sum `w + ∑_{l ∈ A} Fn l (k l)` with `|supp w| = K` and `k l < V` is a pattern. -/
theorem mem_patSet {N V : ℕ} (Fn : Fin N → ℕ → (ZMod p → ZMod 2)) (w : ZMod p → ZMod 2)
    (A : Finset (Fin N)) (k : Fin N → ℕ) (hk : ∀ l ∈ A, k l < V) :
    w + ∑ l ∈ A, Fn l (k l) ∈ patSet V A.card (univ.filter fun i => w i ≠ 0).card Fn := by
  set S := univ.filter fun i => w i ≠ 0
  refine mem_image.mpr ⟨(fun r => some (S.equivFin.symm r : ZMod p),
    fun r => ((A.equivFin.symm r : Fin N), ⟨k (A.equivFin.symm r), hk _ (A.equivFin.symm r).2⟩)),
    mem_univ _, ?_⟩
  unfold encode
  congr 1
  · funext i
    simp only
    by_cases hi : w i = 0
    · rw [hi, if_neg]
      rintro ⟨r, hr⟩
      have hmem := (S.equivFin.symm r).2
      simp only [Option.some.injEq] at hr
      rw [hr] at hmem
      exact (mem_filter.mp hmem).2 hi
    · rw [zmod2_eq_one_of_ne hi, if_pos]
      exact ⟨S.equivFin ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩, by simp⟩
  · rw [← sum_coe_sort A]
    exact Equiv.sum_comp A.equivFin.symm (fun l => Fn (l : Fin N) (k l))

end TP

end EpRigidity
