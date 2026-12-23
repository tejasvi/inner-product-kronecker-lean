import EpRigidity.OVExt.CC0Defs
import EpRigidity.OVExt.Proof
import EpRigidity.Proofs.RS

/-!
# Proofs: `CC⁰[p] ∘ THR` in Theorems 6.8, 6.10, 6.12 and Corollary 6.13 of arXiv:2612.00720v7

`ccComp_poly` (Lemma 6.5(c)): a `CC⁰[p] ∘ THR` circuit of depth `Δ` is a polynomial over `𝔽_p`
of degree at most `(p-1)^Δ` in its threshold gates. A `MOD_p` gate with accepting set `A` on
inputs computed by polynomials `P_i` is `∑_{c ∈ A} (1 - (Y - c)^{p-1})` with `Y = ∑ a_i P_i`, by
Fermat's little theorem. Theorems 6.12(c) and 6.8(b) then give the bounds, and the record's proof
of Theorem 6.10(a) (`rs_core`) gives those of Theorem 6.10(c). `two_of_sum` is the step from the
sum bound to two residues, as in the record's `I_15_two_holds`.
-/

open Finset

namespace EpRigidity

namespace OVExt

open Classical

/-- **Lemma 6.5(c)**: a `CC⁰[p] ∘ THR` circuit of depth `Δ` is a polynomial of degree at most
`(p-1)^Δ` over `𝔽_p` in its threshold gates. -/
theorem ccComp_poly {k s p : ℕ} [hp : Fact p.Prime] {L : Fin s → AffForm k} {Δ : ℕ}
    {f : BVec k → BVec k → Prop} (h : CCComp p L Δ f) :
    ∃ P : MvPolynomial (Fin s) (ZMod p), P.totalDegree ≤ (p - 1) ^ Δ ∧
      ∀ x y, (if f x y then (1 : ZMod p) else 0) =
        MvPolynomial.eval (fun j => if (L j).THR x y then (1 : ZMod p) else 0) P := by
  have hp2 := hp.out.two_le
  induction h with
  | gate j Δ =>
    refine ⟨MvPolynomial.X j, ?_, fun x y => ?_⟩
    · rw [MvPolynomial.totalDegree_X]
      exact Nat.one_le_pow _ _ (by omega)
    · rw [MvPolynomial.eval_X]
  | @mod Δ n a A g hg ih =>
    choose P hPd hPe using ih
    let Y : MvPolynomial (Fin s) (ZMod p) := ∑ i, MvPolynomial.C ((a i : ZMod p)) * P i
    have hYd : Y.totalDegree ≤ (p - 1) ^ Δ := by
      refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact hPd i
    have hterm : ∀ yv c : ZMod p, (1 - (yv - c) ^ (p - 1)) = if yv = c then 1 else 0 := by
      intro yv c
      by_cases hc : yv = c
      · rw [ite_eq_left hc, hc, sub_self, zero_pow (by omega), sub_zero]
      · rw [ite_eq_right hc, ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr hc), sub_self]
    refine ⟨∑ c ∈ univ.filter (fun c : ZMod p => c ∈ A), (1 - (Y - MvPolynomial.C c) ^ (p - 1)),
      ?_, fun x y => ?_⟩
    · refine MvPolynomial.totalDegree_finsetSum_le fun c _ => ?_
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · rw [MvPolynomial.totalDegree_one]
        exact Nat.zero_le _
      · refine (MvPolynomial.totalDegree_pow _ _).trans ?_
        have h1 : (Y - MvPolynomial.C c).totalDegree ≤ (p - 1) ^ Δ :=
          (MvPolynomial.totalDegree_sub _ _).trans (max_le hYd (by
            rw [MvPolynomial.totalDegree_C]
            exact Nat.zero_le _))
        calc (p - 1) * (Y - MvPolynomial.C c).totalDegree ≤ (p - 1) * (p - 1) ^ Δ :=
              Nat.mul_le_mul_left _ h1
          _ = (p - 1) ^ (Δ + 1) := by ring
    · have hv : MvPolynomial.eval (fun j => if (L j).THR x y then (1 : ZMod p) else 0) Y =
          ∑ i, (a i : ZMod p) * (if g i x y then 1 else 0) := by
        simp only [Y, map_sum, map_mul, MvPolynomial.eval_C]
        exact Finset.sum_congr rfl fun i _ => by rw [← hPe i x y]
      rw [map_sum]
      simp only [map_sub, map_one, map_pow, MvPolynomial.eval_C, hv]
      rw [Finset.sum_congr rfl (fun c _ => hterm _ c), Finset.sum_ite_eq]
      by_cases hA : (∑ i, (a i : ZMod p) * (if g i x y then (1 : ZMod p) else 0)) ∈ A
      · rw [ite_eq_left hA, ite_eq_left (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩)]
      · rw [ite_eq_right hA, ite_eq_right (fun h => hA (Finset.mem_filter.mp h).2)]

/-- **Theorem 6.12(d) for `CC⁰[p] ∘ THR`**, from `PlanarPricesHyp`. -/
theorem thm612_d_cc0_holds : thm612_d_cc0 := by
  intro hPP k hk p Δ s hp L h
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hPd, hPe⟩ := ccComp_poly h
  exact (thm612_c_holds hPP k hk (ZMod p) ((p - 1) ^ Δ) s).1 ⟨P, L, hPd, hPe⟩

/-- **Theorem 6.8(c) for `CC⁰[p] ∘ THR`**, `p` odd, from `PlanarPricesHyp`. -/
theorem thm68_c_cc0_holds : thm68_c_cc0 := by
  intro hPP k hk p Δ s hp hp2 L h
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hPd, hPe⟩ := ccComp_poly h
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    have := hp.two_le
    omega
  exact (thm68_b_holds hPP k hk (ZMod p) h2 ((p - 1) ^ Δ) s).1 ⟨P, L, hPd, hPe⟩

/-- The core of the record's proof of Theorem 6.10(a) (`I_15_holds`), for decompositions of the
`g_c` over `𝔽_p` of any costs `2^k X_c`. -/
theorem rs_core (hPP : PlanarPricesHyp) (p q : ℕ) [NeZero q] (hp : p.Prime) (hq : 2 ≤ q)
    (hpq : Nat.Coprime p q) (k : ℕ) (X : ZMod q → ℝ)
    (hDc : ∀ c, ∃ D : Depth2 (ZMod p) (BVec k) (BVec k),
      D.matrix = commMat (ZMod p) (@gModb k q c) ∧ D.cost ≤ 2 ^ k * X c)
    (c₀ : ZMod q) : (2 : ℝ) ^ (gam2 * k) - 1 ≤ ∑ c ∈ Finset.univ.erase c₀, X c := by
  have := Fact.mk hp
  obtain ⟨ω, hω⟩ := exists_primRoot p q (by omega) hpq
  have hω0 : ω ≠ 0 := hω.ne_zero (by omega)
  have hω1 : ω ≠ 1 := hω.ne_one (by omega)
  have hf : Function.Injective (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) :=
    (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
  have hDc' : ∀ c, ∃ D : Depth2 (AlgebraicClosure (ZMod p)) (BVec k) (BVec k),
      D.matrix = commMat (AlgebraicClosure (ZMod p)) (@gModb k q c) ∧ D.cost ≤ 2 ^ k * X c := by
    intro c
    obtain ⟨D, hm, hc⟩ := hDc c
    refine ⟨D.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))), ?_, ?_⟩
    · rw [depth2_map_matrix, hm, commMat_map]
    · rw [depth2_map_cost _ hf]
      exact hc
  choose Dg hDgm hDgc using hDc'
  obtain ⟨DS, hSm, hSc⟩ := Depth2.exists_sum (Finset.univ.erase c₀)
    (fun c => (Dg c).smul (ω ^ c.val - ω ^ c₀.val))
  have hWm : (((Depth2.ones : Depth2 (AlgebraicClosure (ZMod p)) (BVec k) (BVec k)).smul
      (ω ^ c₀.val)).add DS).matrix = kronProd (fun _ : Fin k => matM _ ω) := by
    rw [Depth2.add_matrix, Depth2.smul_matrix, Depth2.ones_matrix, hSm]
    ext x y
    rw [kronProd_matM_apply, ← W_entry hω.pow_eq_one x y c₀]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Depth2.smul_matrix, hDgm,
      onesMat, Matrix.of_apply, smul_eq_mul, mul_one]
  have h5 := (I_5_holds hPP (AlgebraicClosure (ZMod p)) k (fun _ => matM _ ω)
    (fun _ => nondeg_matM hω0 hω1) _ hWm).1
  rw [rpow_Ed2] at h5
  have hc1 := ones_cost_BVec (R := AlgebraicClosure (ZMod p)) k
  have hc2 := Depth2.smul_cost (ω ^ c₀.val)
    (Depth2.ones : Depth2 (AlgebraicClosure (ZMod p)) (BVec k) (BVec k))
  have hc3 := Depth2.add_cost ((Depth2.ones : Depth2 (AlgebraicClosure (ZMod p)) (BVec k)
    (BVec k)).smul (ω ^ c₀.val)) DS
  have hc4 : ∑ c ∈ Finset.univ.erase c₀, ((Dg c).smul (ω ^ c.val - ω ^ c₀.val)).cost ≤
      ∑ c ∈ Finset.univ.erase c₀, 2 ^ k * X c :=
    Finset.sum_le_sum fun c _ => (Depth2.smul_cost _ _).trans (hDgc c)
  have hc5 : ∑ c ∈ Finset.univ.erase c₀, 2 ^ k * X c =
      2 ^ k * ∑ c ∈ Finset.univ.erase c₀, X c := by
    rw [Finset.mul_sum]
  have hcost : (((Depth2.ones : Depth2 (AlgebraicClosure (ZMod p)) (BVec k) (BVec k)).smul
      (ω ^ c₀.val)).add DS).cost ≤ 2 ^ k * (1 + ∑ c ∈ Finset.univ.erase c₀, X c) := by
    rw [mul_add, mul_one, ← hc5]
    linarith
  have := le_of_mul_le_mul_left (h5.trans hcost) (by positivity)
  linarith

/-- **Theorem 6.10(c) for `CC⁰[p] ∘ THR`, part (a)**, from `PlanarPricesHyp`. -/
theorem thm610_c_cc0_holds : thm610_c_cc0 := by
  intro hPP p q _ hp hq hpq k _ Δ s L hcc c₀
  have : Fact p.Prime := ⟨hp⟩
  refine rs_core hPP p q hp hq hpq k
    (fun c => ((s c : ℝ) + 1) ^ ((p - 1) ^ Δ) * ((k : ℝ) + 2) ^ ((p - 1) ^ Δ)) (fun c => ?_) c₀
  obtain ⟨P, hPd, hPe⟩ := ccComp_poly (hcc c)
  obtain ⟨P', hdeg', hml', hcard', hIP⟩ := ml_of_poly (fun j => (L c j).THR) P hPd hPe
  obtain ⟨DM, hDm, hDc⟩ := poly_depth2 (fun j => (L c j).THR)
    (2 ^ k * ((k : ℝ) + 2) ^ ((p - 1) ^ Δ)) ((p - 1) ^ Δ)
    (fun T hT => and_thr_depth2_le (ZMod p) (L c) T hT) P' hdeg' hml'
  refine ⟨DM, ?_, ?_⟩
  · rw [hDm]
    ext x y
    rw [Matrix.of_apply]
    exact (hIP x y).symm
  · have hcard'' : (P'.support.card : ℝ) ≤ ((s c : ℝ) + 1) ^ ((p - 1) ^ Δ) := by
      exact_mod_cast hcard'
    calc DM.cost ≤ P'.support.card * (2 ^ k * ((k : ℝ) + 2) ^ ((p - 1) ^ Δ)) := hDc
      _ ≤ ((s c : ℝ) + 1) ^ ((p - 1) ^ Δ) * (2 ^ k * ((k : ℝ) + 2) ^ ((p - 1) ^ Δ)) :=
          mul_le_mul_of_nonneg_right hcard'' (by positivity)
      _ = 2 ^ k * (((s c : ℝ) + 1) ^ ((p - 1) ^ Δ) * ((k : ℝ) + 2) ^ ((p - 1) ^ Δ)) := by ring

/-- Fixing the residue bits `w` of a `CC⁰[p] ∘ THR` circuit on `(x, y, w)`. -/
theorem ccCompX_fix {k nb s p : ℕ} {L : Fin s → AffFormX k nb} {Δ : ℕ}
    {f : BVec k → BVec k → (Fin nb → Fin 2) → Prop} (h : CCCompX p L Δ f)
    (w : Fin nb → Fin 2) : CCComp p (fun j => (L j).fix w) Δ (fun x y => f x y w) := by
  induction h with
  | gate j Δ =>
    have e : (fun x y => (L j).THR x y w) = ((L j).fix w).THR :=
      funext fun x => funext fun y => propext ((AffFormX.fix_THR (L j) w x y).symm)
    rw [e]
    exact CCComp.gate j Δ
  | mod a A g hg ih =>
    exact CCComp.mod a A (fun i x y => g i x y w) ih

/-- **Theorem 6.10(c) for `CC⁰[p] ∘ THR`, part (b)**, from `PlanarPricesHyp`. -/
theorem thm610_b_cc0_holds : thm610_b_cc0 := by
  intro hPP p q hp hq hpq k hk Δ s L h
  have : NeZero q := ⟨by omega⟩
  have hw : ∀ c : ZMod q, ∃ w : Fin (Nat.clog 2 q) → Fin 2, ((bitsVal w : ℕ) : ZMod q) = c :=
    fun c => exists_bits c
  choose w hwc using hw
  have hcc : ∀ c : ZMod q, CCComp p (fun j => (L j).fix (w c)) Δ (@gModb k q c) := by
    intro c
    have e : (@gModb k q c) = fun x y => bigGb q x y (w c) := by
      funext x y
      unfold gModb bigGb
      rw [hwc c]
    rw [e]
    exact ccCompX_fix h (w c)
  have h15 := thm610_c_cc0_holds hPP p q hp hq hpq k hk Δ (fun _ => s)
    (fun c => fun j => (L j).fix (w c)) hcc 0
  have hcard : (Finset.univ.erase (0 : ZMod q)).card = q - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at h15
  have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hq1] at h15
  exact h15

/-- **Theorem 6.10(b)** in the paper's form, from `PlanarPricesHyp`: a `MOD_p ∘ THR` circuit is a
`CC⁰[p] ∘ THR` circuit of depth `1`. -/
theorem thm610_b_holds : thm610_b := by
  intro hPP p q hp hq hpq k hk s hG
  obtain ⟨a, A, L, hf⟩ := hG
  have hcc : CCCompX p L 1 (fun x y w => bigGb q x y w) := by
    have e : (fun x y w => bigGb q x y w) = fun x y w =>
        (∑ j, (a j : ZMod p) * (if (L j).THR x y w then 1 else 0)) ∈ A :=
      funext fun x => funext fun y => funext fun w => propext (hf x y w)
    rw [e]
    exact CCCompX.mod a A (fun j => (L j).THR) (fun j => CCCompX.gate j 0)
  have h := thm610_b_cc0_holds hPP p q hp hq hpq k hk 1 s L hcc
  rw [pow_one] at h
  exact h

/-- From `∑_{c ≠ c*} X_c ≥ B` for every `c*` to two residues `c₁ ≠ c₂`, at least one of them
nonzero, with `(q-1) X_c ≥ B` (as in the record's `I_15_two_holds`). -/
theorem two_of_sum {q : ℕ} [NeZero q] (hq : 2 ≤ q) (X : ZMod q → ℝ) (B : ℝ)
    (h : ∀ c₀ : ZMod q, B ≤ ∑ c ∈ Finset.univ.erase c₀, X c) : TwoResidues q B X := by
  obtain ⟨c₁, -, hc₁⟩ := Finset.exists_max_image Finset.univ X Finset.univ_nonempty
  have hne : (Finset.univ.erase c₁).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ZMod.card]
    omega
  obtain ⟨c₂, hc₂mem, hc₂⟩ := Finset.exists_max_image (Finset.univ.erase c₁) X hne
  have hsum : ∑ c ∈ Finset.univ.erase c₁, X c ≤ (Finset.univ.erase c₁).card • X c₂ :=
    Finset.sum_le_card_nsmul _ _ _ hc₂
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
    nsmul_eq_mul] at hsum
  have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hq1] at hsum
  have hqpos : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have h2 : B ≤ ((q : ℝ) - 1) * X c₂ := (h c₁).trans hsum
  have hne12 : c₁ ≠ c₂ := (Finset.ne_of_mem_erase hc₂mem).symm
  refine ⟨c₁, c₂, hne12, ?_,
    h2.trans (mul_le_mul_of_nonneg_left (hc₁ c₂ (Finset.mem_univ _)) hqpos), h2⟩
  by_cases h1 : c₁ = 0
  · exact Or.inr fun h0 => hne12 (h1.trans h0.symm)
  · exact Or.inl h1

/-- **Theorem 6.10(c) for `CC⁰[p] ∘ THR`, part (a), second sentence**, from `PlanarPricesHyp`. -/
theorem thm610_c_cc0_two_holds : thm610_c_cc0_two := by
  intro hPP p q _ hp hq hpq k hk Δ s L hcc
  exact two_of_sum hq _ _ (thm610_c_cc0_holds hPP p q hp hq hpq k hk Δ s L hcc)

/-- **Corollary 6.13(a), second sentence**, from `PlanarPricesHyp`. -/
theorem cor613_cc0_holds : cor613_cc0 := by
  intro hPP p Δ hp
  have hD : 1 ≤ (p - 1) ^ Δ := Nat.one_le_pow _ _ (by have := hp.two_le; omega)
  obtain ⟨c, hc, k₀, hk₀⟩ := OV.exp_growth ((p - 1) ^ Δ) (6 + (p - 1) ^ Δ) hD
    (16 * 6 ^ 6 * 3 ^ ((p - 1) ^ Δ)) (fun k s => ∃ L : Fin s → AffForm k, CCComp p L Δ (@IPb k))
    (fun k hk s hs => by
      obtain ⟨L, hL⟩ := hs
      exact poly_bound_aux hk (thm612_d_cc0_holds hPP k hk p Δ s hp L hL))
  exact ⟨c, hc, k₀, fun k hk s L hL => hk₀ k hk s ⟨L, hL⟩⟩

/-- **Corollary 6.13(c)**, from `PlanarPricesHyp`: the upper bound is the record's `I_15_upper`
and the lower bound comes from the record's `I_15_G`, with `γ ≤ β`. -/
theorem cor613_c_holds : cor613_c := by
  intro hPP p q hp hq hpq
  refine ⟨fun k x y w => I_15_upper_holds q k x y w, ?_⟩
  have hp1 : 1 ≤ p - 1 := by
    have := hp.two_le
    omega
  refine OV.exp_growth (p - 1) (p - 1) hp1 ((q : ℝ) * 3 ^ (p - 1))
    (fun k s => ModComputesG p q s k) (fun k hk s hs => ?_)
  have h1 := I_15_G_holds hPP p q hp hq hpq k hk s hs
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hγ : (2 : ℝ) ^ (gam4 * k) ≤ (2 : ℝ) ^ (gam2 * k) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right Dichotomy.gam4_le_gam2 (Nat.cast_nonneg k))
  calc (2 : ℝ) ^ (gam4 * k) ≤ (2 : ℝ) ^ (gam2 * k) := hγ
    _ ≤ q * ((s : ℝ) + 1) ^ (p - 1) * ((k : ℝ) + 2) ^ (p - 1) := h1
    _ ≤ q * ((s : ℝ) + 1) ^ (p - 1) * (3 * (k : ℝ)) ^ (p - 1) := by
        gcongr
        linarith
    _ = (q : ℝ) * 3 ^ (p - 1) * (k : ℝ) ^ (p - 1) * ((s : ℝ) + 1) ^ (p - 1) := by ring

/-- The `k + ℓ` threshold gates of Theorem 6.10(d) on `(x, y, w)`: `[x_i + y_i ≥ 2]` for `i < k`
and `[w_j ≥ 1]` for `j < ℓ`. -/
def andGates (k ℓ : ℕ) (i : Fin (k + ℓ)) : AffFormX k ℓ :=
  Fin.addCases (motive := fun _ => AffFormX k ℓ)
    (fun i => ⟨fun j => if j = i then 1 else 0, fun j => if j = i then 1 else 0, fun _ => 0, 2⟩)
    (fun m => ⟨fun _ => 0, fun _ => 0, fun j => if j = m then 1 else 0, 1⟩) i

/-- The multiplicities of Theorem 6.10(d): `1` for `x_i ∧ y_i` and `-2^j` for `w_j`. -/
def andMults (k ℓ : ℕ) (i : Fin (k + ℓ)) : ℤ :=
  Fin.addCases (motive := fun _ => ℤ) (fun _ => 1) (fun m => -((2 : ℤ) ^ (m : ℕ))) i

theorem andGates_left {k ℓ : ℕ} (i : Fin k) (x y : BVec k) (w : Fin ℓ → Fin 2) :
    (andGates k ℓ (Fin.castAdd ℓ i)).THR x y w ↔ x i = 1 ∧ y i = 1 := by
  simp only [andGates, Fin.addCases_left, AffFormX.THR, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, add_zero]
  simp only [bval]
  generalize x i = u
  generalize y i = v
  fin_cases u <;> fin_cases v <;> norm_num

theorem andGates_right {k ℓ : ℕ} (m : Fin ℓ) (x y : BVec k) (w : Fin ℓ → Fin 2) :
    (andGates k ℓ (Fin.natAdd k m)).THR x y w ↔ w m = 1 := by
  simp only [andGates, Fin.addCases_right, AffFormX.THR, zero_mul, Finset.sum_const_zero,
    zero_add, ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  generalize w m = u
  fin_cases u <;> norm_num

/-- **Theorem 6.10(d), second sentence**: the identity of the record's `I_15_upper`, with
`x_i ∧ y_i` and `w_j` computed by threshold gates. -/
theorem thm610_d_holds : thm610_d := by
  intro q k
  refine ⟨andMults k (Nat.clog 2 q), {0}, andGates k (Nat.clog 2 q), fun x y w => ?_⟩
  have h1 : ∀ i : Fin k, ((andMults k (Nat.clog 2 q) (Fin.castAdd _ i) : ℤ) : ZMod q) *
      (if (andGates k (Nat.clog 2 q) (Fin.castAdd _ i)).THR x y w then 1 else 0) =
      (((x i : ℕ) * (y i : ℕ) : ℕ) : ZMod q) := by
    intro i
    simp only [andMults, Fin.addCases_left, Int.cast_one, one_mul]
    by_cases h : (andGates k (Nat.clog 2 q) (Fin.castAdd _ i)).THR x y w
    · rw [ite_eq_left h]
      obtain ⟨hx, hy⟩ := (andGates_left i x y w).mp h
      rw [hx, hy]
      simp
    · rw [ite_eq_right h]
      have h' : ¬ (x i = 1 ∧ y i = 1) := fun h' => h ((andGates_left i x y w).mpr h')
      revert h'
      generalize x i = u
      generalize y i = v
      fin_cases u <;> fin_cases v <;> simp
  have h2 : ∀ m : Fin (Nat.clog 2 q),
      ((andMults k (Nat.clog 2 q) (Fin.natAdd k m) : ℤ) : ZMod q) *
        (if (andGates k (Nat.clog 2 q) (Fin.natAdd k m)).THR x y w then 1 else 0) =
      -((((w m : ℕ) * 2 ^ (m : ℕ) : ℕ)) : ZMod q) := by
    intro m
    simp only [andMults, Fin.addCases_right]
    by_cases h : (andGates k (Nat.clog 2 q) (Fin.natAdd k m)).THR x y w
    · rw [ite_eq_left h, (andGates_right m x y w).mp h]
      simp
    · rw [ite_eq_right h]
      have h0 : w m = 0 := by
        have h' : w m ≠ 1 := fun h' => h ((andGates_right m x y w).mpr h')
        revert h'
        generalize w m = u
        fin_cases u <;> simp
      rw [h0]
      simp
  rw [I_15_upper_holds q k x y w, Set.mem_singleton_iff, Fin.sum_univ_add, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  simp only [h1, h2]

end OVExt

end EpRigidity
