import EpRigidity.Proofs.V4.ModmSparse
import EpRigidity.Proofs.V4.RampsDiag1
import EpRigidity.Proofs.V4.RampsFS

/-!
# The decomposition `T = T₀ + P + ξ₀J` over an arbitrary commutative ring

The statements of Lemma 7.69 used in Proposition 7.71 hold over every commutative ring `R`:

* `P` lies on at most `⌊4L⌋ + 1` cyclic diagonals (`onDiagonals_bandP`);
* `Φ T^d_u = Φ T₀ + Φ P`, the constant `ξ₀J` being annihilated (`phiOp_jump_R`);
* on a cyclic diagonal, `(ΦP)|_δ` takes at most `3^σ(p+2)+1` values as `d` varies
  (`exists_diag_values_R`), and `(ΦT₀)|_δ` at most `2p` values, since `T₀` depends on `d` only through
  the position of `d/λ + 2L` among the integers `−(p−1), …, p−1` (`exists_T0_values`);
* `Φ` commutes with scalars, and a matrix is nonzero on at most `tnnz` cyclic diagonals.
-/

open Finset

set_option linter.unusedSectionVars false

namespace EpRigidity

namespace TP

open Classical

variable {p : ℕ} [NeZero p] {R : Type*} [CommRing R]

theorem phiOp_smul (Γ : List (ZMod p)) (c : R) (X : TMat p R) :
    phiOp Γ (c • X) = c • phiOp Γ X := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.smul_apply, phiOp_apply, phiOp_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun α _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun β _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  ring

theorem onDiagonals_bandP {u : Fin p → ℝ} {a b : ZMod p} {L lam mu : ℝ} {η : Fin p → ℝ}
    (hp : p.Prime) (ha : a ≠ 0) (hlam : 0 < lam) (hL : 0 ≤ L) (hη : ∀ i, |η i| ≤ L)
    (hu : ∀ i, u i = lam * (ramp a b i + η i) + mu) (d : ℝ) :
    OnDiagonals (bandP (R := R) u a b L lam d) (⌊4 * L⌋₊ + 1) := by
  haveI := Fact.mk hp
  set c := d / lam + 2 * L
  refine ⟨(Ico ⌈c - 4 * L⌉ ⌈c⌉).image fun δ : ℤ => a⁻¹ * (δ : ZMod p), ?_, ?_⟩
  · refine card_image_le.trans ?_
    rw [Int.card_Ico]
    have h1 := Int.ceil_add_le (c - 4 * L) (4 * L)
    have h2 := Int.ceil_le_floor_add_one (4 * L)
    rw [sub_add_cancel] at h1
    have h3 : (⌊4 * L⌋₊ : ℤ) = ⌊4 * L⌋ := Int.natCast_floor_eq_floor (by linarith)
    omega
  · intro i j hij
    obtain ⟨h1, h2⟩ := band_support hlam hη hu (ite_sub_ite_ne_zero hij)
    refine mem_image.mpr ⟨((a * i + b).val : ℤ) - (a * j + b).val, ?_, ?_⟩
    · have hcast : ((((a * i + b).val : ℤ) - (a * j + b).val : ℤ) : ℝ) =
          rampZ a b i - rampZ a b j := by
        simp [rampZ]
      rw [mem_Ico, Int.ceil_le, Int.lt_ceil, hcast]
      exact ⟨h1, h2⟩
    · push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      field_simp
      ring

theorem phiOp_jump_R {Γ : List (ZMod p)} (hΓ : Γ ≠ []) (u : Fin p → ℝ) (a b : ZMod p)
    (L lam d : ℝ) :
    phiOp Γ (jumpTorus (R := R) u d) =
      phiOp Γ (bandT0 a b L lam d) + phiOp Γ (bandP u a b L lam d) := by
  have h : (jumpTorus (R := R) u d) = bandT0 a b L lam d + bandP u a b L lam d +
      Matrix.of fun _ _ => ((if d / lam + 2 * L ≤ 0 then 1 else 0) - (if d ≤ 0 then 1 else 0) +
        (0 : R)) := by
    refine Matrix.ext fun i j => ?_
    simp only [jumpTorus, bandT0, bandP, Matrix.add_apply, Matrix.of_apply]
    ring
  rw [h, phiOp_add, phiOp_add,
    phiOp_additive hΓ (fun _ => (if d / lam + 2 * L ≤ 0 then 1 else 0) -
      (if d ≤ 0 then 1 else 0)) (fun _ => 0), add_zero]

theorem exists_diag_values_R (Γ : List (ZMod p)) (u : Fin p → ℝ) (a b : ZMod p) (L lam : ℝ)
    (hlam : 0 < lam) (δ : ZMod p) :
    ∃ Fn : ℕ → (ZMod p → R), ∀ d : ℝ, ∃ k, k < 3 ^ Γ.length * (p + 2) + 1 ∧
      dvec (phiOp Γ (bandP (R := R) u a b L lam d)) δ = Fn k := by
  haveI : Inhabited R := ⟨0⟩
  set BB := (diagShifts Γ).biUnion fun e => bandBreaks u a L lam (δ + e)
  have hBB : BB.card ≤ 3 ^ Γ.length * (p + 2) := by
    calc BB.card ≤ ∑ e ∈ diagShifts Γ, (bandBreaks u a L lam (δ + e)).card := card_biUnion_le
      _ ≤ ∑ _e ∈ diagShifts Γ, (p + 2) := sum_le_sum fun e _ => card_bandBreaks u a L lam _
      _ = (diagShifts Γ).card * (p + 2) := by rw [sum_const, smul_eq_mul]
      _ ≤ 3 ^ Γ.length * (p + 2) := Nat.mul_le_mul_right _ (card_diagShifts Γ)
  obtain ⟨Fn, hFn⟩ := exists_factor_rank
    (fun d => dvec (phiOp Γ (bandP (R := R) u a b L lam d)) δ) BB (by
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

/-- The breakpoints of `T₀` as a function of the cut. -/
noncomputable def t0Breaks (L lam : ℝ) : Finset ℝ :=
  (Icc (-((p : ℤ) - 1)) ((p : ℤ) - 1)).image fun k : ℤ => lam * ((k : ℝ) - 2 * L)

theorem card_t0Breaks (L lam : ℝ) : (t0Breaks (p := p) L lam).card ≤ 2 * p - 1 := by
  unfold t0Breaks
  refine card_image_le.trans ?_
  rw [Int.card_Icc]
  have : 1 ≤ p := NeZero.pos p
  omega

theorem rampZ_sub_mem (a b i j : ZMod p) :
    ∃ k : ℤ, k ∈ Icc (-((p : ℤ) - 1)) ((p : ℤ) - 1) ∧ rampZ a b i - rampZ a b j = k := by
  refine ⟨((a * i + b).val : ℤ) - (a * j + b).val, ?_, by simp [rampZ]⟩
  have h1 := ZMod.val_lt (a * i + b)
  have h2 := ZMod.val_lt (a * j + b)
  rw [mem_Icc]
  constructor <;> omega

theorem bandT0_const {a b : ZMod p} {L lam : ℝ} (hlam : 0 < lam) {d d' : ℝ} (hdd : d ≤ d')
    (hB : ∀ β ∈ t0Breaks (p := p) L lam, β < d ∨ d' ≤ β) :
    bandT0 (R := R) a b L lam d = bandT0 a b L lam d' := by
  have key : ∀ k : ℤ, k ∈ Icc (-((p : ℤ) - 1)) ((p : ℤ) - 1) →
      (if d / lam + 2 * L ≤ (k : ℝ) then (1 : R) else 0) =
        if d' / lam + 2 * L ≤ (k : ℝ) then 1 else 0 := by
    intro k hk
    have hiff : ∀ z : ℝ, (z / lam + 2 * L ≤ (k : ℝ) ↔ z ≤ lam * ((k : ℝ) - 2 * L)) := by
      intro z
      have hz : lam * (z / lam) = z := by field_simp
      constructor
      · intro h
        have := mul_le_mul_of_nonneg_left (show z / lam ≤ (k : ℝ) - 2 * L by linarith) hlam.le
        linarith
      · intro h
        by_contra hc
        push Not at hc
        have := mul_lt_mul_of_pos_left (show (k : ℝ) - 2 * L < z / lam by linarith) hlam
        linarith
    simp only [hiff]
    exact ite_le_const hdd (hB _ (mem_image_of_mem _ hk))
  refine Matrix.ext fun i j => ?_
  unfold bandT0
  obtain ⟨k, hk, hkeq⟩ := rampZ_sub_mem a b i j
  have h0 : (0 : ℤ) ∈ Icc (-((p : ℤ) - 1)) ((p : ℤ) - 1) := by
    rw [mem_Icc]
    have : 1 ≤ p := NeZero.pos p
    constructor <;> omega
  have k0 := key 0 h0
  push_cast at k0
  rw [hkeq, key k hk, k0]

theorem exists_T0_values (Γ : List (ZMod p)) (a b : ZMod p) (L lam : ℝ) (hlam : 0 < lam)
    (δ : ZMod p) :
    ∃ Fn : ℕ → (ZMod p → R), ∀ d : ℝ, ∃ k, k < 2 * p ∧
      dvec (phiOp Γ (bandT0 (R := R) a b L lam d)) δ = Fn k := by
  haveI : Inhabited R := ⟨0⟩
  obtain ⟨Fn, hFn⟩ := exists_factor_rank
    (fun d => dvec (phiOp Γ (bandT0 (R := R) a b L lam d)) δ) (t0Breaks L lam) (by
      intro d d' hdd hB
      rw [bandT0_const hlam hdd hB])
  refine ⟨Fn, fun d => ⟨((t0Breaks (p := p) L lam).filter fun β => β < d).card, ?_, hFn d⟩⟩
  have h1 := card_le_card (filter_subset (fun β => β < d) (t0Breaks (p := p) L lam))
  have h2 := card_t0Breaks (p := p) L lam
  have : 1 ≤ p := NeZero.pos p
  omega

theorem card_diags_le_tnnz (X : TMat p R) :
    (univ.filter fun δ : ZMod p => dvec X δ ≠ 0).card ≤ tnnz X := by
  rw [← sum_diag_card X]
  calc (univ.filter fun δ : ZMod p => dvec X δ ≠ 0).card =
        ∑ δ ∈ univ.filter (fun δ : ZMod p => dvec X δ ≠ 0), 1 := by simp
    _ ≤ ∑ δ ∈ univ.filter (fun δ : ZMod p => dvec X δ ≠ 0),
          (univ.filter fun i => X i (i - δ) ≠ 0).card := by
        refine sum_le_sum fun δ hδ => ?_
        have hne := (mem_filter.mp hδ).2
        obtain ⟨i, hi⟩ : ∃ i, dvec X δ i ≠ 0 := by
          by_contra h
          push Not at h
          exact hne (funext h)
        exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    _ ≤ ∑ δ : ZMod p, (univ.filter fun i => X i (i - δ) ≠ 0).card :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

theorem tnnz_T0_le_R [DecidableEq R] (hp : p.Prime) (hp3 : 3 ≤ p) {A : Finset (ZMod p)}
    {a : ZMod p} (ha : a ∈ A) (ha0 : a ≠ 0) {j : ℤ} (hj1 : 1 ≤ |j|) {K : ℕ} (hjK : |j| ≤ K)
    (hK : 2 * K < p) (b : ZMod p) (L lam d : ℝ) :
    tnnz (phiOp (gamOf A) (bandT0 (R := R) (a * (j : ZMod p)) b L lam d)) ≤
      8 * K ^ 2 * 6 ^ (A.card - 1) := by
  haveI := Fact.mk hp
  have hs := mem_gamOf ha
  rw [phiOp_erase hs]
  have hlen : ((gamOf A).erase a⁻¹).length = A.card - 1 := by
    rw [List.length_erase_of_mem hs, gamOf_length]
  have h1 := tnnz_phiOp_le ((gamOf A).erase a⁻¹)
    (opD a⁻¹ (opE a⁻¹ (bandT0 (R := R) (a * (j : ZMod p)) b L lam d)))
  rw [hlen] at h1
  have hj0 : (j : ZMod p) ≠ 0 := by
    intro h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    have h2 := Int.le_of_dvd (by omega : 0 < |j|) ((dvd_abs (p : ℤ) j).mpr h0)
    omega
  have h2 := tnnz_sparseR (R := R) hp b (d / lam + 2 * L) (mul_ne_zero ha0 hj0) (inv_ne_zero ha0)
    j (by field_simp) (by omega)
  have h3 : (tnnz (opD a⁻¹ (opE a⁻¹ (bandT0 (R := R) (a * (j : ZMod p)) b L lam d))) : ℤ) ≤
      8 * K ^ 2 := by
    refine h2.trans ?_
    have : j ^ 2 ≤ (K : ℤ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg j) hjK 2
    linarith
  have h4 : tnnz (opD a⁻¹ (opE a⁻¹ (bandT0 (R := R) (a * (j : ZMod p)) b L lam d))) ≤
      8 * K ^ 2 := by exact_mod_cast h3
  calc _ ≤ 6 ^ (A.card - 1) * tnnz (opD a⁻¹ (opE a⁻¹
        (bandT0 (R := R) (a * (j : ZMod p)) b L lam d))) := h1
    _ ≤ 6 ^ (A.card - 1) * (8 * K ^ 2) := Nat.mul_le_mul_left _ h4
    _ = 8 * K ^ 2 * 6 ^ (A.card - 1) := by ring

end TP

end EpRigidity
