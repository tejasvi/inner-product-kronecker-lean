import EpRigidity.Proofs.V4.RampsFS
import EpRigidity.Proofs.V4.RampsRF

/-!
# Theorem 7.56 (row flips), deterministic part

For threshold gates `[⟨u_g,x⟩ + ⟨v_g,y⟩ ≥ θ_g]` write `d_g` for the cut, `ι_g(i,j) = u_g(i) − u_g(j)`
and `ν_g(i) = v_g(i)(1 − 2y_i)`; flipping `y_i` changes `d_g` to `d_g − ν_g(i)`.

* **Flip identity** (from Lemma 7.73): if `C = IP_q` at `(x,y)`, at `(x, y ⊕ e_i)` and at all their
  swaps, `(x,y)` has level one and `i ∈ x̄`, then for `j ∈ x`,
  `∑_g ([ι_g(i,j) ≥ d_g − ν_g(i)] − [ι_g(i,j) ≥ d_g]) = y_j` (`flip_identity`).
* A term with `Δ_g^{(i)}[i,j] ≠ 0` has `ι_g(i,j)` between `d_g − ν_g(i)` and `d_g`; for a gate
  `L`-close to a slope with ramp unit `λ` and `|v_g| ≤ ωλ`, this forces
  `|d_g| ≤ λ(p − 1 + 2L + ω)` and confines `i − j` to at most `⌊2ω + 4L⌋ + 1` cyclic diagonals
  (`flip_support`).
* A function of `d` that is constant on every `[d, d')` free of breakpoints takes its values in
  `valsOf f B = f(B ∪ {M + 1})` (`mem_valsOf`), a set of at most `|B| + 1` elements that depends only
  on `f` and `B`.
* `card_fiber_inj_le`: a counting lemma for events `Φ(y) ∈ U(y)` where `Φ` reads `y` injectively on
  a set `T` of coordinates and `U` depends only on the other coordinates.
* The activity window: for every `y`, at most a fraction `64(1 + 2F)(1 + ω/(p−1))/√p` of the `x`
  have `|d_g| ≤ λ(p − 1 + 2L + ω)` (`card_wide_window_le`).
-/

open Finset

set_option linter.unusedSectionVars false

namespace EpRigidity

namespace TP

open Classical

/-! ## Counting with partial information -/

theorem card_fiber_inj_le {ι F V : Type*} [Fintype ι] [DecidableEq ι] [Fintype F] [DecidableEq F]
    [DecidableEq V] (T : Finset ι) (Φ : (ι → F) → V) (U : (ι → F) → Finset V) (M : ℝ)
    (hΦ : ∀ y y', (∀ k, k ∉ T → y k = y' k) → Φ y = Φ y' → y = y')
    (hU : ∀ y y', (∀ k, k ∉ T → y k = y' k) → U y = U y')
    (hM : ∀ y, ((U y).card : ℝ) ≤ M) (hM0 : 0 ≤ M) (P : (ι → F) → Prop) [DecidablePred P]
    (hP : ∀ y, P y → Φ y ∈ U y) :
    ((univ.filter P).card : ℝ) ≤ M * Fintype.card F ^ (Fintype.card ι - T.card) := by
  set π : (ι → F) → ({k // k ∉ T} → F) := fun y k => y k
  have hfib : ∀ w : {k // k ∉ T} → F, (((univ.filter P).filter fun y => π y = w).card : ℝ) ≤ M := by
    intro w
    rcases ((univ.filter P).filter fun y => π y = w).eq_empty_or_nonempty with h | ⟨y₀, hy₀⟩
    · rw [h, card_empty, Nat.cast_zero]
      exact hM0
    · have hy₀' := mem_filter.mp hy₀
      have hagree : ∀ y ∈ (univ.filter P).filter (fun y => π y = w), ∀ k, k ∉ T → y k = y₀ k := by
        intro y hy k hk
        have h1 := (mem_filter.mp hy).2
        have h2 := hy₀'.2
        have := congrFun (h1.trans h2.symm) ⟨k, hk⟩
        exact this
      have hcard : ((univ.filter P).filter fun y => π y = w).card ≤ (U y₀).card := by
        apply card_le_card_of_injOn Φ
        · intro y hy
          have hPy := (mem_filter.mp (mem_filter.mp hy).1).2
          rw [mem_coe, ← hU y y₀ (hagree y hy)]
          exact hP y hPy
        · intro y hy y' hy' h
          exact hΦ y y' (fun k hk => (hagree y hy k hk).trans (hagree y' hy' k hk).symm) h
      exact (Nat.cast_le.mpr hcard).trans (hM y₀)
  rw [card_eq_sum_card_fiberwise (f := π) (t := univ) (fun _ _ => mem_univ _)]
  push_cast
  calc _ ≤ ∑ _w : {k // k ∉ T} → F, M := sum_le_sum fun w _ => hfib w
    _ = M * Fintype.card F ^ (Fintype.card ι - T.card) := by
        rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_subtype_compl,
          Fintype.card_coe]
        push_cast
        ring

/-! ## Values of piecewise constant functions -/

/-- The values of a function constant between the breakpoints `B`. -/
noncomputable def valsOf {β : Type*} [DecidableEq β] (f : ℝ → β) (B : Finset ℝ) : Finset β :=
  (insert (∑ b ∈ B, |b| + 1) B).image f

theorem card_valsOf_le {β : Type*} [DecidableEq β] (f : ℝ → β) (B : Finset ℝ) :
    (valsOf f B).card ≤ B.card + 1 :=
  card_image_le.trans (card_insert_le _ _)

theorem mem_valsOf {β : Type*} [DecidableEq β] (f : ℝ → β) (B : Finset ℝ)
    (hf : ∀ d d', d ≤ d' → (∀ b ∈ B, b < d ∨ d' ≤ b) → f d = f d') (d : ℝ) :
    f d ∈ valsOf f B := by
  set M := ∑ b ∈ B, |b|
  have hM : ∀ b ∈ B, b ≤ M := fun b hb =>
    (le_abs_self b).trans (single_le_sum (f := fun b => |b|) (fun _ _ => abs_nonneg _) hb)
  unfold valsOf
  by_cases h : ∃ b ∈ B, d ≤ b
  · set B' := B.filter fun b => d ≤ b
    have hne : B'.Nonempty := by
      obtain ⟨b, hb, hdb⟩ := h
      exact ⟨b, mem_filter.mpr ⟨hb, hdb⟩⟩
    set b₀ := B'.min' hne
    have hb₀ := mem_filter.mp (B'.min'_mem hne)
    have heq : f d = f b₀ := hf d b₀ hb₀.2 (fun b hb => by
      by_cases hdb : d ≤ b
      · right
        exact B'.min'_le b (mem_filter.mpr ⟨hb, hdb⟩)
      · left
        push Not at hdb
        exact hdb)
    rw [heq]
    exact mem_image_of_mem _ (mem_insert_of_mem hb₀.1)
  · push Not at h
    rcases le_total d (M + 1) with hd | hd
    · rw [hf d (M + 1) hd (fun b hb => Or.inl (h b hb))]
      exact mem_image_of_mem _ (mem_insert_self _ _)
    · rw [← hf (M + 1) d hd (fun b hb => Or.inl (by linarith [hM b hb]))]
      exact mem_image_of_mem _ (mem_insert_self _ _)

/-! ## The flip identity -/

variable {p : ℕ} [NeZero p]

/-- `ν_g(i) = v_g(i)(1 − 2y_i)`. -/
noncomputable def nuG (g : ThrGate p) (y : BVec p) (i : Fin p) : ℝ := g.v i * (1 - 2 * bval y i)

/-- `Δ_g^{(i)}[i,j] = [ι_g(i,j) ≥ d_g − ν_g(i)] − [ι_g(i,j) ≥ d_g]` over `𝔽₂`. -/
noncomputable def flipD (g : ThrGate p) (x y : BVec p) (i j : Fin p) : ZMod 2 :=
  (if cut g.toDir x y - nuG g y i ≤ g.w i - g.w j then 1 else 0) -
    (if cut g.toDir x y ≤ g.w i - g.w j then 1 else 0)

theorem cut_flip (g : ThrGate p) (x y : BVec p) (i : Fin p) :
    cut g.toDir x (Function.update y i (1 - y i)) = cut g.toDir x y - nuG g y i := by
  unfold cut ThrGate.toDir nuG
  simp only
  have h : ∑ k, g.v k * bval (Function.update y i (1 - y i)) k =
      ∑ k, g.v k * bval y k + g.v i * (1 - 2 * bval y i) := by
    have e : ∀ k, g.v k * bval (Function.update y i (1 - y i)) k =
        g.v k * bval y k + if k = i then g.v i * (1 - 2 * bval y i) else 0 := by
      intro k
      by_cases hk : k = i
      · subst hk
        simp only [Function.update_self, if_true, bval]
        rcases Fin.exists_fin_two.mp ⟨y k, rfl⟩ with h | h <;> rw [h] <;> norm_num
      · simp [hk, bval, Function.update_of_ne hk]
    simp_rw [e]
    rw [sum_add_distrib, sum_ite_eq']
    simp
  rw [h]
  ring

theorem blocks_bswap {B : Set ℕ} {x : BVec p} {a b : Fin p} (ha : x a = 0) (hb : x b = 1)
    (hx : (∑ i, (x i : ℕ)) ∈ B) : (∑ i, (bswap x a b i : ℕ)) ∈ B := by
  have hab : a ≠ b := DT.bswap_ne ha hb
  have h1 := DT.inner_bswap (fun _ => (1 : ℝ)) ha hb
  simp only [one_mul, sub_self, add_zero] at h1
  have h2 : ∑ i, (bswap x a b i : ℕ) = ∑ i, (x i : ℕ) := by
    have : (∑ i, ((bswap x a b i : ℕ) : ℝ)) = ∑ i, ((x i : ℕ) : ℝ) := by
      simpa [bval] using h1
    exact_mod_cast this
  rw [h2]
  exact hx

/-- **The flip identity.** -/
theorem flip_identity (hM2 : nc_thm_M2) {q N : ℕ} (hq : 3 ≤ q) (g : Fin N → ThrGate p)
    {α : ZMod 2} {B : Set ℕ}
    (hC : ∀ x y : BVec p, (∑ i, (x i : ℕ)) ∈ B →
      (parL (fun l => (g l).toDir) x y = α ↔ IPq q x y))
    {x y : BVec p} (hx : (∑ i, (x i : ℕ)) ∈ B) (hlev : OnLevel q 1 x y) {i j : Fin p}
    (hi : x i = 0) (hj : x j = 1) :
    ∑ l, flipD (g l) x y i j = zb (y j) := by
  set y' := Function.update y i (1 - y i)
  have hRF := nc_lem_RF_of hM2 q p N (fun l => (g l).toDir) α x y i hq hlev hi
    (hC x y hx) (hC x y' hx) (fun a b ha hb => hC _ y (blocks_bswap ha hb hx))
    (fun a b ha hb => hC _ y' (blocks_bswap ha hb hx))
  obtain ⟨h1, h2⟩ := hRF
  have h3 := h2 i j hi hj
  rw [h1, if_pos rfl, one_mul] at h3
  have h4 : parL (fun l => (g l).toDir) (bswap x i j) y' -
      parL (fun l => (g l).toDir) (bswap x i j) y = zb (y j) := by
    rw [← h3]
    ring
  rw [← h4]
  unfold parL
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun l _ => ?_
  unfold flipD
  have e1 := DT.fires_bswap_iff ((g l).toDir) (y := y') hi hj
  have e2 := DT.fires_bswap_iff ((g l).toDir) (y := y) hi hj
  rw [← cut_eq_DT] at e1 e2
  rw [cut_flip] at e1
  have hw : ((g l).toDir).u = (g l).w := rfl
  rw [hw] at e1 e2
  by_cases h5 : ((g l).toDir).fires (bswap x i j) y' <;>
    by_cases h6 : ((g l).toDir).fires (bswap x i j) y
  · rw [if_pos h5, if_pos h6, if_pos (e1.mp h5), if_pos (e2.mp h6)]
  · rw [if_pos h5, if_neg h6, if_pos (e1.mp h5), if_neg (fun h => h6 (e2.mpr h))]
  · rw [if_neg h5, if_pos h6, if_neg (fun h => h5 (e1.mpr h)), if_pos (e2.mp h6)]
  · rw [if_neg h5, if_neg h6, if_neg (fun h => h5 (e1.mpr h)), if_neg (fun h => h6 (e2.mpr h))]

/-! ## Support of the flip terms -/

theorem flip_support {g : ThrGate p} {a b : ZMod p} {L lam mu ω : ℝ} {η : Fin p → ℝ}
    (hlam : 0 < lam) (hη : ∀ i, |η i| ≤ L) (hu : ∀ i, g.w i = lam * (ramp a b i + η i) + mu)
    (hv : ∀ i, |g.v i| ≤ ω * lam) {x y : BVec p} {i j : ZMod p}
    (h : flipD g x y (ofZ i) (ofZ j) ≠ 0) :
    |cut g.toDir x y| ≤ lam * (p - 1 + 2 * L + ω) ∧
      cut g.toDir x y / lam - ω - 2 * L ≤ rampZ a b i - rampZ a b j ∧
      rampZ a b i - rampZ a b j ≤ cut g.toDir x y / lam + ω + 2 * L := by
  have hne := ite_sub_ite_ne_zero h
  set d := cut g.toDir x y
  set ν := nuG g y (ofZ i)
  have hν : |ν| ≤ ω * lam := by
    simp only [ν, nuG, abs_mul]
    have : |1 - 2 * bval y (ofZ i)| = 1 := by
      unfold bval
      rcases Fin.exists_fin_two.mp ⟨y (ofZ i), rfl⟩ with h | h <;> rw [h] <;> norm_num
    rw [this, mul_one]
    exact hv _
  have hι : g.w (ofZ i) - g.w (ofZ j) =
      lam * (rampZ a b i - rampZ a b j + (η (ofZ i) - η (ofZ j))) := by
    rw [hu, hu, ramp_ofZ, ramp_ofZ]
    ring
  have hclose : |g.w (ofZ i) - g.w (ofZ j) - d| ≤ |ν| := by
    rw [abs_le]
    by_cases h1 : d - ν ≤ g.w (ofZ i) - g.w (ofZ j)
    · have h2 : ¬ d ≤ g.w (ofZ i) - g.w (ofZ j) := fun h2 => hne ⟨fun _ => h2, fun _ => h1⟩
      push Not at h2
      constructor <;> linarith [neg_abs_le ν, le_abs_self ν]
    · have h2 : d ≤ g.w (ofZ i) - g.w (ofZ j) := by
        by_contra h2
        exact hne ⟨fun h' => absurd h' h1, fun h' => absurd h' h2⟩
      push Not at h1
      constructor <;> linarith [neg_abs_le ν, le_abs_self ν]
  have e1 := abs_le.mp (hη (ofZ i))
  have e2 := abs_le.mp (hη (ofZ j))
  have hR1 : 0 ≤ rampZ a b i := Nat.cast_nonneg _
  have hR2 : 0 ≤ rampZ a b j := Nat.cast_nonneg _
  have hR3 : rampZ a b i ≤ p - 1 := by
    have : (a * i + b).val + 1 ≤ p := ZMod.val_lt _
    have : (((a * i + b).val + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast this
    simp only [rampZ]
    push_cast at this
    linarith
  have hR4 : rampZ a b j ≤ p - 1 := by
    have : (a * j + b).val + 1 ≤ p := ZMod.val_lt _
    have : (((a * j + b).val + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast this
    simp only [rampZ]
    push_cast at this
    linarith
  rw [hι] at hclose
  have hc := abs_le.mp (hclose.trans hν)
  have hd1 : lam * (d / lam) = d := by field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_le]
    constructor <;> nlinarith
  · have : lam * (d / lam - ω - 2 * L) ≤ lam * (rampZ a b i - rampZ a b j) := by nlinarith
    exact le_of_mul_le_mul_left this hlam
  · have : lam * (rampZ a b i - rampZ a b j) ≤ lam * (d / lam + ω + 2 * L) := by nlinarith
    exact le_of_mul_le_mul_left this hlam

/-- The diagonals reachable by a flip term at cut `d`. -/
noncomputable def flipDiags (a : ZMod p) (L lam ω d : ℝ) : Finset (ZMod p) :=
  (Icc ⌈d / lam - ω - 2 * L⌉ ⌊d / lam + ω + 2 * L⌋).image fun δ : ℤ => a⁻¹ * (δ : ZMod p)

theorem card_flipDiags (a : ZMod p) {L lam ω : ℝ} (hL : 0 ≤ L) (hω : 0 ≤ ω) (d : ℝ) :
    (flipDiags a L lam ω d).card ≤ ⌊2 * ω + 4 * L⌋₊ + 1 := by
  unfold flipDiags
  refine card_image_le.trans ?_
  rw [Int.card_Icc]
  have h1 : (⌊d / lam + ω + 2 * L⌋ : ℝ) ≤ d / lam + ω + 2 * L := Int.floor_le _
  have h2 : d / lam - ω - 2 * L ≤ (⌈d / lam - ω - 2 * L⌉ : ℝ) := Int.le_ceil _
  have h3 : ⌊d / lam + ω + 2 * L⌋ - ⌈d / lam - ω - 2 * L⌉ ≤ ⌊2 * ω + 4 * L⌋ := by
    apply Int.le_floor.mpr
    push_cast
    linarith
  have h4 : (⌊2 * ω + 4 * L⌋₊ : ℤ) = ⌊2 * ω + 4 * L⌋ := Int.natCast_floor_eq_floor (by linarith)
  omega

theorem flip_diag_mem (hp : p.Prime) {g : ThrGate p} {a b : ZMod p} {L lam mu ω : ℝ}
    {η : Fin p → ℝ} (ha : a ≠ 0) (hlam : 0 < lam) (hη : ∀ i, |η i| ≤ L)
    (hu : ∀ i, g.w i = lam * (ramp a b i + η i) + mu) (hv : ∀ i, |g.v i| ≤ ω * lam)
    {x y : BVec p} {i j : ZMod p} (h : flipD g x y (ofZ i) (ofZ j) ≠ 0) :
    i - j ∈ flipDiags a L lam ω (cut g.toDir x y) := by
  haveI := Fact.mk hp
  obtain ⟨-, h1, h2⟩ := flip_support hlam hη hu hv h
  refine mem_image.mpr ⟨((a * i + b).val : ℤ) - (a * j + b).val, ?_, ?_⟩
  · have hcast : ((((a * i + b).val : ℤ) - (a * j + b).val : ℤ) : ℝ) =
        rampZ a b i - rampZ a b j := by
      simp [rampZ]
    rw [mem_Icc, Int.ceil_le, Int.le_floor, hcast]
    exact ⟨h1, h2⟩
  · push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    field_simp
    ring

/-! ## The activity window -/

theorem card_wide_window_le {u : Fin p → ℝ} {τ F lam L ω : ℝ} (hflat : IsFlat τ u)
    (hτ : τ = (1 + 2 * F) / Real.sqrt p) (hF : 0 ≤ F) (hlam : 0 < lam) (hL : 0 ≤ L)
    (hω : 0 ≤ ω) (hp3 : 3 ≤ p)
    (hvar : lam * (p - 1 + 2 * L) ≤
      2 * F * Real.sqrt (∑ i, (u i - (∑ j, u j) / p) ^ 2) / Real.sqrt p) (t : ℝ) :
    ((univ.filter fun x : BVec p => |t - ∑ i, u i * bval x i| ≤ lam * (p - 1 + 2 * L + ω)).card :
        ℝ) ≤ 64 * (1 + 2 * F) * (1 + ω / (p - 1)) / Real.sqrt p * 2 ^ p := by
  have hpr : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hp0 : (0 : ℝ) < p := by linarith
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hn := DT.nrm_pos hflat.1
  set nu := DT.nrm u with hnu
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  set lam' := τ * nu + lam * (p - 1 + 2 * L + ω) with hlam'
  have hwide : 0 ≤ lam * (p - 1 + 2 * L + ω) := mul_nonneg hlam.le (by linarith)
  have hτnu : 0 ≤ τ * nu := mul_nonneg hτ0.le hn.le
  have hlam'0 : 0 < lam' := add_pos_of_pos_of_nonneg (mul_pos hτ0 hn) hwide
  have hM : ∀ i, |u i| ≤ 2 * lam' := by
    intro i
    have h1 : |u i| ≤ τ * nu := hflat.2 i
    simp only [lam']
    linarith
  have hwin := DT.card_window_bvec u hflat.1 t lam' hlam'0 hM
  have hsub : (univ.filter fun x : BVec p => |t - ∑ i, u i * bval x i| ≤
      lam * (p - 1 + 2 * L + ω)) ⊆
      univ.filter fun x : BVec p => |∑ i, u i * bval x i - t| ≤ lam' := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    rw [abs_sub_comm]
    have : 0 ≤ τ * nu := by positivity
    linarith
  have hSle : Real.sqrt (∑ i, (u i - (∑ j, u j) / p) ^ 2) ≤ nu := by
    apply Real.sqrt_le_sqrt
    rw [sum_var_eq u hp0.ne']
    nlinarith [sq_nonneg ((∑ j, u j) / p)]
  have hlamnu : lam * (p - 1 + 2 * L) ≤ 2 * F * nu / Real.sqrt p :=
    hvar.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSle (by positivity))
      hsp.le)
  have hp1 : (0 : ℝ) < p - 1 := by linarith
  have hratio : lam * (p - 1 + 2 * L + ω) / nu ≤ 2 * F * (1 + ω / (p - 1)) / Real.sqrt p := by
    have hA : lam * (p - 1 + 2 * L + ω) = lam * (p - 1 + 2 * L) * (1 + ω / (p - 1 + 2 * L)) := by
      field_simp
    have hB : 1 + ω / (p - 1 + 2 * L) ≤ 1 + ω / (p - 1) := by
      have : ω / (p - 1 + 2 * L) ≤ ω / (p - 1) :=
        div_le_div_of_nonneg_left hω hp1 (by linarith)
      linarith
    rw [hA, div_le_iff₀ hn]
    calc lam * (p - 1 + 2 * L) * (1 + ω / (p - 1 + 2 * L)) ≤
          (2 * F * nu / Real.sqrt p) * (1 + ω / (p - 1)) :=
          mul_le_mul hlamnu hB (by positivity) (by positivity)
      _ = 2 * F * (1 + ω / (p - 1)) / Real.sqrt p * nu := by ring
  calc _ ≤ ((univ.filter fun x : BVec p => |∑ i, u i * bval x i - t| ≤ lam').card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ 32 * (lam' / nu) * 2 ^ p := hwin
    _ = 32 * (τ + lam * (p - 1 + 2 * L + ω) / nu) * 2 ^ p := by
        simp only [lam']
        field_simp
    _ ≤ 32 * ((1 + 2 * F) / Real.sqrt p + 2 * F * (1 + ω / (p - 1)) / Real.sqrt p) * 2 ^ p := by
        rw [hτ]
        gcongr
    _ ≤ 64 * (1 + 2 * F) * (1 + ω / (p - 1)) / Real.sqrt p * 2 ^ p := by
        have hω1 : 0 ≤ ω / (p - 1) := by positivity
        rw [← add_div]
        have : 32 * ((1 + 2 * F + 2 * F * (1 + ω / (p - 1))) / Real.sqrt p) ≤
            64 * (1 + 2 * F) * (1 + ω / (p - 1)) / Real.sqrt p := by
          rw [mul_div_assoc', div_le_div_iff_of_pos_right hsp]
          nlinarith
        nlinarith [pow_pos (two_pos (α := ℝ)) p]

end TP

end EpRigidity
