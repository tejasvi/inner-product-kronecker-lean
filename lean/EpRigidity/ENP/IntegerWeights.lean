import EpRigidity.ENP.Basic

/-!
# Integer weights for threshold functions (Muroga; Paper I §6.7, "Integer weights")

Every threshold function `f : {0,1}^h → Bool` (`f z ↔ θ ≤ w · z` for some real `w, θ`) equals
`[w' · z ≥ θ']` for integers `w'_i, θ'` of absolute value at most `(h+1)!`.

Proof plan (no polyhedral theory in Mathlib, so the vertex is reached by hand):
1. *Strict feasibility.* With `σ_z = 2 f(z) − 1 ∈ {±1}` and rows `a_z = σ_z · (z, −1) ∈ ℝ^{h+1}`, the
   polyhedron `P = {x : a_z · x ≥ 1 ∀ z}` is nonempty: lower `θ` below every value `w · z < θ`, then
   rescale.
2. *Rows span.* The rows `(z, −1)` span `ℝ^{h+1}` (`z = 0` and `z = e_i`), hence so do the `a_z`.
3. *Climbing to a vertex.* If the tight rows at `x ∈ P` have rank `< h+1`, a nonzero `d` orthogonal to
   them exists; some row has `a_z · d ≠ 0` by 2; choose the sign so that some `a_z · d < 0` and move
   to `x + λ* d` with `λ* = min_{a_z·d<0} (a_z·x − 1)/(−a_z·d)`: still in `P`, and a new tight row
   outside the old span appears. By induction, some `x ∈ P` has tight rows of rank `h+1`.
4. *Cramer.* `h+1` linearly independent tight rows give an invertible `{0,±1}` matrix `M` with
   `M x = 1`; `x_i = det M_i / det M`, integers of absolute value `≤ (h+1)!` (`Matrix.det_le`).
   Multiplying by `|det M|` keeps `a_z · x ≥ 1 > 0`, so `f z ↔ θ' ≤ w' · z` with integer `w', θ'`.

The paper's bound is `(h+1)^{(h+1)/2}` (Hadamard); `(h+1)!` serves the same purpose.

The main result is `integer_weights`.
-/

namespace EpRigidity.ENP

/-- `f` is a threshold function on `{0,1}^h`. -/
def IsThreshold {h : ℕ} (f : (Fin h → Bool) → Bool) : Prop :=
  ∃ (w : Fin h → ℝ) (θ : ℝ), ∀ z, f z = true ↔ θ ≤ ∑ i, w i * bit z i

/-- Step 1: a strictly separating representation, `σ_z (w · z − θ) ≥ 1` for all `z`. -/
theorem threshold_strict {h : ℕ} {f : (Fin h → Bool) → Bool} (hf : IsThreshold f) :
    ∃ (w : Fin h → ℝ) (θ : ℝ), ∀ z,
      (f z = true → 1 ≤ (∑ i, w i * bit z i) - θ) ∧
      (f z = false → 1 ≤ θ - ∑ i, w i * bit z i) := by
  classical
  obtain ⟨w, θ, hwθ⟩ := hf
  -- the gaps `θ − w·z > 0` of the points with `f z = false`, and their minimum `g > 0`
  let val : (Fin h → Bool) → ℝ := fun z => ∑ i, w i * bit z i
  let neg : Finset (Fin h → Bool) := Finset.univ.filter (fun z => f z = false)
  -- shift: θ₁ = θ − g/2 where g = min gap (or 1 if no false point); then scale by 2/g
  by_cases hne : neg.Nonempty
  · let g : ℝ := (neg.image (fun z => θ - val z)).min' (hne.image (fun z => θ - val z))
    have hgpos : 0 < g := by
      have hmem := Finset.min'_mem (neg.image (fun z => θ - val z)) (hne.image (fun z => θ - val z))
      obtain ⟨z, hz, hzg⟩ := Finset.mem_image.mp hmem
      have hfz : f z = false := (Finset.mem_filter.mp hz).2
      have : ¬ θ ≤ val z := by
        intro hle; have := (hwθ z).mpr hle; rw [hfz] at this; exact Bool.false_ne_true this
      have hpos : 0 < θ - val z := by linarith [not_le.mp this]
      rw [hzg] at hpos
      exact hpos
    have hgle : ∀ z, f z = false → g ≤ θ - val z := by
      intro z hz
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩, rfl⟩)
    refine ⟨fun i => (2 / g) * w i, (2 / g) * (θ - g / 2), fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
    · have hle : θ ≤ val z := (hwθ z).mp hz
      have hsum : (∑ i, (2 / g) * w i * bit z i) = (2 / g) * val z := by
        simp only [val, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsum]
      rw [show (2 / g) * val z - (2 / g) * (θ - g / 2) = (2 / g) * (val z - θ) + 1 by
        field_simp; ring]
      have : 0 ≤ (2 / g) * (val z - θ) := mul_nonneg (by positivity) (by linarith)
      linarith
    · have hgap := hgle z hz
      have hsum : (∑ i, (2 / g) * w i * bit z i) = (2 / g) * val z := by
        simp only [val, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsum]
      rw [show (2 / g) * (θ - g / 2) - (2 / g) * val z = (2 / g) * (θ - val z) - 1 by
        field_simp; ring]
      have h2 : 2 ≤ (2 / g) * (θ - val z) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hgpos]; linarith
      linarith
  · -- no `false` point: every `z` satisfies `θ ≤ w·z`; take `w = 0`, `θ = -1`
    refine ⟨fun _ => 0, -1, fun z => ⟨fun _ => by simp, fun hz => ?_⟩⟩
    exact absurd ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩⟩ hne

end EpRigidity.ENP
/-! ## Steps 2–4: the rows span, climbing to a vertex, Cramer -/

namespace EpRigidity.ENP

open Matrix

variable {h : ℕ}

/-- The sign `σ_z = 2 f(z) − 1`. -/
def sgn (f : (Fin h → Bool) → Bool) (z : Fin h → Bool) : ℝ := if f z then 1 else -1

/-- The constraint row `a_z = σ_z · (z, −1)` on `ℝ^{Option (Fin h)}` (`none` is the threshold). -/
def row (f : (Fin h → Bool) → Bool) (z : Fin h → Bool) : Option (Fin h) → ℝ
  | some i => sgn f z * bit z i
  | none => -sgn f z

/-- The polyhedron `P = {x | a_z · x ≥ 1 ∀ z}`. -/
def Feas (f : (Fin h → Bool) → Bool) (x : Option (Fin h) → ℝ) : Prop :=
  ∀ z, 1 ≤ row f z ⬝ᵥ x

/-- The span of the tight rows at `x`. -/
noncomputable def tightSpan (f : (Fin h → Bool) → Bool) (x : Option (Fin h) → ℝ) :
    Submodule ℝ (Option (Fin h) → ℝ) :=
  Submodule.span ℝ {a | ∃ z, a = row f z ∧ row f z ⬝ᵥ x = 1}

/-- Step 2: the rows span the whole space. -/
theorem rows_span_top (f : (Fin h → Bool) → Bool) :
    Submodule.span ℝ (Set.range (row f)) = ⊤ := by
  classical
  -- `e_none = −σ_0 · a_0` and `e_i = σ_{e_i} a_{e_i} − σ_0 a_0`... it suffices that every
  -- standard basis vector is in the span
  rw [eq_top_iff]
  intro v _
  have hσ : ∀ z, sgn f z * sgn f z = 1 := fun z => by unfold sgn; split_ifs <;> norm_num
  -- `u_z := σ_z • a_z = (z, −1)`
  have hu : ∀ z, (sgn f z) • row f z = fun o => match o with
      | some i => bit z i | none => -1 := by
    intro z; funext o; cases o with
    | none => simp [row, ← mul_assoc, hσ]
    | some i => simp [row, ← mul_assoc, hσ]
  have huMem : ∀ z, (fun o : Option (Fin h) => match o with
      | some i => bit z i | none => (-1 : ℝ)) ∈ Submodule.span ℝ (Set.range (row f)) := by
    intro z; rw [← hu z]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨z, rfl⟩)
  -- `e_none = −u_0`, `e_i = u_{e_i} − u_0`
  let z0 : Fin h → Bool := fun _ => false
  have hsingle : ∀ o : Option (Fin h), Pi.single o (1 : ℝ) ∈ Submodule.span ℝ (Set.range (row f)) := by
    intro o
    cases o with
    | none =>
      have : Pi.single none (1 : ℝ) = -(fun o : Option (Fin h) => match o with
          | some i => bit z0 i | none => (-1 : ℝ)) := by
        funext o; cases o <;> simp [z0, bit, Pi.single_apply]
      rw [this]; exact Submodule.neg_mem _ (huMem z0)
    | some i =>
      let zi : Fin h → Bool := fun j => decide (j = i)
      have : Pi.single (some i) (1 : ℝ) = (fun o : Option (Fin h) => match o with
          | some j => bit zi j | none => (-1 : ℝ)) - (fun o : Option (Fin h) => match o with
          | some j => bit z0 j | none => (-1 : ℝ)) := by
        funext o; cases o with
        | none => simp
        | some j => by_cases hj : j = i <;> simp [zi, z0, bit, hj, Pi.single_apply]
      rw [this]; exact Submodule.sub_mem _ (huMem zi) (huMem z0)
  have hps : ∀ o : Option (Fin h), (fun j => if o = j then (1 : ℝ) else 0) = Pi.single o 1 :=
    fun o => by funext j; simp [Pi.single_apply, eq_comm]
  rw [pi_eq_sum_univ v]
  refine Submodule.sum_mem _ fun o _ => Submodule.smul_mem _ _ ?_
  rw [hps]
  exact hsingle o

end EpRigidity.ENP

namespace EpRigidity.ENP

open Matrix

variable {h : ℕ}

/-- `f' a = a ⬝ᵥ d` for the vector `d o = f' (e_o)` of a linear functional on `ℝ^ι`. -/
theorem dual_apply_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f' : Module.Dual ℝ (ι → ℝ)) (a : ι → ℝ) :
    f' a = a ⬝ᵥ (fun o => f' (Pi.single o 1)) := by
  have hps : ∀ o : ι, (fun j => if o = j then (1 : ℝ) else 0) = Pi.single o 1 :=
    fun o => by funext j; simp [Pi.single_apply, eq_comm]
  conv_lhs => rw [pi_eq_sum_univ a]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hps]

/-- Step 3, one climb: if the tight rows at `x ∈ P` do not span, there is `x' ∈ P` whose tight rows
span strictly more. -/
theorem climb (f : (Fin h → Bool) → Bool) {x : Option (Fin h) → ℝ} (hx : Feas f x)
    (hlt : tightSpan f x < ⊤) :
    ∃ x', Feas f x' ∧ tightSpan f x < tightSpan f x' := by
  classical
  obtain ⟨f', hf'0, hf'map⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hlt inferInstance
  set d : Option (Fin h) → ℝ := fun o => f' (Pi.single o 1) with hd
  have hdot : ∀ a, f' a = a ⬝ᵥ d := fun a => dual_apply_eq_dotProduct f' a
  -- tight rows are orthogonal to `d`
  have htight0 : ∀ z, row f z ⬝ᵥ x = 1 → row f z ⬝ᵥ d = 0 := by
    intro z hz
    have hmem : row f z ∈ tightSpan f x := Submodule.subset_span ⟨z, rfl, hz⟩
    have : f' (row f z) ∈ (tightSpan f x).map f' := Submodule.mem_map_of_mem hmem
    rw [hf'map, Submodule.mem_bot] at this
    rw [← hdot]; exact this
  -- some row is not orthogonal to `d`
  have hsome : ∃ z, row f z ⬝ᵥ d ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hf'0
    have hker : Submodule.span ℝ (Set.range (row f)) ≤ LinearMap.ker f' := by
      rw [Submodule.span_le]
      rintro _ ⟨z, rfl⟩
      simp [LinearMap.mem_ker, hdot, hall z]
    rw [rows_span_top, top_le_iff] at hker
    exact LinearMap.ker_eq_top.mp hker
  -- choose the sign of the direction so that some row decreases
  obtain ⟨d', hd'tight, hd'neg⟩ : ∃ d' : Option (Fin h) → ℝ,
      (∀ z, row f z ⬝ᵥ x = 1 → row f z ⬝ᵥ d' = 0) ∧ ∃ z, row f z ⬝ᵥ d' < 0 := by
    obtain ⟨z, hz⟩ := hsome
    rcases lt_or_gt_of_ne hz with hlt' | hgt
    · exact ⟨d, htight0, z, hlt'⟩
    · refine ⟨-d, fun z' hz' => by simp [dotProduct_neg, htight0 z' hz'], z, ?_⟩
      simp [dotProduct_neg]; linarith
  -- the step length
  let N : Finset (Fin h → Bool) := Finset.univ.filter (fun z => row f z ⬝ᵥ d' < 0)
  have hN : N.Nonempty := by
    obtain ⟨z, hz⟩ := hd'neg; exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩⟩
  let q : (Fin h → Bool) → ℝ := fun z => (row f z ⬝ᵥ x - 1) / (-(row f z ⬝ᵥ d'))
  obtain ⟨zs, hzsN, hzsmin⟩ := N.exists_min_image q hN
  have hzsneg : row f zs ⬝ᵥ d' < 0 := (Finset.mem_filter.mp hzsN).2
  have hq0 : ∀ z ∈ N, 0 ≤ q z := by
    intro z hz
    have hneg : row f z ⬝ᵥ d' < 0 := (Finset.mem_filter.mp hz).2
    exact div_nonneg (by linarith [hx z]) (by linarith)
  set lam := q zs with hlam
  refine ⟨x + lam • d', fun z => ?_, ?_⟩
  · -- feasibility
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    by_cases hz : row f z ⬝ᵥ d' < 0
    · have hzN : z ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩
      have hle : lam ≤ q z := hzsmin z hzN
      have hpos : 0 < -(row f z ⬝ᵥ d') := by linarith
      have : lam * (-(row f z ⬝ᵥ d')) ≤ row f z ⬝ᵥ x - 1 := by
        have := mul_le_mul_of_nonneg_right hle hpos.le
        simpa [q, div_mul_cancel₀ _ hpos.ne'] using this
      nlinarith
    · push Not at hz
      have : 0 ≤ lam * row f z ⬝ᵥ d' := mul_nonneg (hq0 zs hzsN) hz
      linarith [hx z]
  · -- the tight span grows strictly
    have hsub : tightSpan f x ≤ tightSpan f (x + lam • d') := by
      apply Submodule.span_mono
      rintro _ ⟨z, rfl, hz⟩
      refine ⟨z, rfl, ?_⟩
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hd'tight z hz, mul_zero, add_zero, hz]
    have hnew : row f zs ∈ tightSpan f (x + lam • d') := by
      apply Submodule.subset_span
      refine ⟨zs, rfl, ?_⟩
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      have hpos : 0 < -(row f zs ⬝ᵥ d') := by linarith
      have hne : row f zs ⬝ᵥ d' ≠ 0 := ne_of_lt hzsneg
      simp only [lam, q]
      field_simp
      ring
    have hnotold : row f zs ∉ tightSpan f x := by
      intro hmem
      -- every element of the tight span is orthogonal to `d'`
      have horth : ∀ a ∈ tightSpan f x, a ⬝ᵥ d' = 0 := by
        intro a ha
        induction ha using Submodule.span_induction with
        | mem a ha => obtain ⟨z, rfl, hz⟩ := ha; exact hd'tight z hz
        | zero => simp
        | add a b _ _ ha hb => simp [add_dotProduct, ha, hb]
        | smul c a _ ha => simp [smul_dotProduct, ha]
      have := horth _ hmem
      linarith
    exact lt_of_le_of_ne hsub (fun heq => hnotold (heq ▸ hnew))

end EpRigidity.ENP

namespace EpRigidity.ENP

open Matrix

variable {h : ℕ}

/-- `a_z · x = σ_z (∑_i z_i x_i − x_none)`. -/
theorem row_dotProduct (f : (Fin h → Bool) → Bool) (z : Fin h → Bool)
    (x : Option (Fin h) → ℝ) :
    row f z ⬝ᵥ x = sgn f z * ((∑ i, bit z i * x (some i)) - x none) := by
  rw [dotProduct, Fintype.sum_option]
  simp only [row]
  rw [mul_sub, Finset.mul_sum]
  have : ∀ i, sgn f z * bit z i * x (some i) = sgn f z * (bit z i * x (some i)) :=
    fun i => mul_assoc _ _ _
  simp only [this]
  ring

theorem sgn_of_true {f : (Fin h → Bool) → Bool} {z : Fin h → Bool} (hz : f z = true) :
    sgn f z = 1 := by simp [sgn, hz]

theorem sgn_of_false {f : (Fin h → Bool) → Bool} {z : Fin h → Bool} (hz : f z = false) :
    sgn f z = -1 := by simp [sgn, hz]

/-- Step 1 restated: `P` is nonempty. -/
theorem feas_of_threshold {f : (Fin h → Bool) → Bool} (hf : IsThreshold f) :
    ∃ x, Feas f x := by
  obtain ⟨w, θ, hwθ⟩ := threshold_strict hf
  refine ⟨fun o => match o with | some i => w i | none => θ, fun z => ?_⟩
  rw [row_dotProduct]
  have hs : (∑ i, bit z i * w i) = ∑ i, w i * bit z i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  show 1 ≤ sgn f z * ((∑ i, bit z i * w i) - θ)
  rw [hs]
  cases hfz : f z
  · rw [sgn_of_false hfz]; have := (hwθ z).2 hfz; linarith
  · rw [sgn_of_true hfz]; have := (hwθ z).1 hfz; linarith

/-- Step 3, iterated: some point of `P` has tight rows spanning the whole space. -/
theorem exists_full_tight (f : (Fin h → Bool) → Bool) {x₀ : Option (Fin h) → ℝ}
    (hx₀ : Feas f x₀) : ∃ x, Feas f x ∧ tightSpan f x = ⊤ := by
  classical
  have hbdd : ∀ x, Module.finrank ℝ (tightSpan f x) ≤ Fintype.card (Option (Fin h)) := by
    intro x
    calc Module.finrank ℝ (tightSpan f x) ≤ Module.finrank ℝ (Option (Fin h) → ℝ) :=
          Submodule.finrank_le _
      _ = Fintype.card (Option (Fin h)) := Module.finrank_fintype_fun_eq_card ℝ
  let P : ℕ → Prop := fun n => ∃ x, Feas f x ∧ n ≤ Module.finrank ℝ (tightSpan f x)
  have hP0 : P 0 := ⟨x₀, hx₀, Nat.zero_le _⟩
  obtain ⟨x, hx, hxn⟩ : P (Nat.findGreatest P (Fintype.card (Option (Fin h)))) :=
    Nat.findGreatest_spec (Nat.zero_le _) hP0
  refine ⟨x, hx, ?_⟩
  by_contra hne
  obtain ⟨x', hx', hlt⟩ := climb f hx (lt_top_iff_ne_top.mpr hne)
  have h1 : Module.finrank ℝ (tightSpan f x) < Module.finrank ℝ (tightSpan f x') :=
    Submodule.finrank_lt_finrank_of_lt hlt
  have h2 : Module.finrank ℝ (tightSpan f x') ≤
      Nat.findGreatest P (Fintype.card (Option (Fin h))) :=
    Nat.le_findGreatest (hbdd x') ⟨x', hx', le_rfl⟩
  omega

/-! ### Step 4: Cramer -/

/-- Integer versions of `σ`, the bits and the rows. -/
def sgnZ (f : (Fin h → Bool) → Bool) (z : Fin h → Bool) : ℤ := if f z then 1 else -1

/-- The integer row `σ_z (z, −1)`. -/
def rowZ (f : (Fin h → Bool) → Bool) (z : Fin h → Bool) : Option (Fin h) → ℤ
  | some i => sgnZ f z * bitZ z i
  | none => -sgnZ f z

theorem row_eq_cast (f : (Fin h → Bool) → Bool) (z : Fin h → Bool) :
    row f z = fun o => ((rowZ f z o : ℤ) : ℝ) := by
  funext o
  cases o with
  | none => simp only [row, rowZ, sgn, sgnZ]; split_ifs <;> norm_num
  | some i => simp only [row, rowZ, sgn, sgnZ, bit, bitZ]; split_ifs <;> norm_num

theorem rowZ_abs_le (f : (Fin h → Bool) → Bool) (z : Fin h → Bool) (o : Option (Fin h)) :
    |rowZ f z o| ≤ 1 := by
  cases o with
  | none => simp only [rowZ, sgnZ]; split_ifs <;> norm_num
  | some i => simp only [rowZ, sgnZ, bitZ]; split_ifs <;> norm_num

/-- **Integer weights (Muroga).** A threshold function on `{0,1}^h` is `[w · z ≥ θ]` with integer
weights and threshold of absolute value at most `(h+1)!`. -/
theorem integer_weights {f : (Fin h → Bool) → Bool} (hf : IsThreshold f) :
    ∃ (w : Fin h → ℤ) (θ : ℤ), (∀ i, |w i| ≤ (h + 1).factorial) ∧ |θ| ≤ (h + 1).factorial ∧
      ∀ z, f z = true ↔ θ ≤ ∑ i, w i * bitZ z i := by
  classical
  obtain ⟨x₀, hx₀⟩ := feas_of_threshold hf
  obtain ⟨x, hx, htop⟩ := exists_full_tight f hx₀
  -- the tight rows as an indexed family
  let R : {z : Fin h → Bool // row f z ⬝ᵥ x = 1} → (Option (Fin h) → ℝ) := fun z => row f z.1
  have hspanR : Submodule.span ℝ (Set.range R) = ⊤ := by
    rw [← htop]
    unfold tightSpan
    congr 1
    ext a
    constructor
    · rintro ⟨z, rfl⟩; exact ⟨z.1, rfl, z.2⟩
    · rintro ⟨z, rfl, hz⟩; exact ⟨⟨z, hz⟩, rfl⟩
  obtain ⟨κ, ι, hι, hspan, hli⟩ := exists_linearIndependent' ℝ R
  have hκfin : Finite κ := Finite.of_injective ι hι
  let _ : Fintype κ := Fintype.ofFinite κ
  have hspan' : Submodule.span ℝ (Set.range (R ∘ ι)) = ⊤ := hspan.trans hspanR
  have hcard : Fintype.card κ = Fintype.card (Option (Fin h)) := by
    have h1 := finrank_span_eq_card hli
    rw [hspan', finrank_top, Module.finrank_fintype_fun_eq_card] at h1
    exact h1.symm
  let e : Option (Fin h) ≃ κ := Fintype.equivOfCardEq hcard.symm
  let zs : Option (Fin h) → (Fin h → Bool) := fun o => (ι (e o)).1
  have hzs : ∀ o, row f (zs o) ⬝ᵥ x = 1 := fun o => (ι (e o)).2
  let A : Matrix (Option (Fin h)) (Option (Fin h)) ℝ := Matrix.of fun o p => row f (zs o) p
  have hArow : A.row = (R ∘ ι) ∘ e := by funext o p; rfl
  have hAunit : IsUnit A := by
    rw [← Matrix.linearIndependent_row_iff_isUnit, hArow]
    exact hli.comp e e.injective
  have hAx : A *ᵥ x = fun _ => 1 := by
    funext o; exact hzs o
  have hdet : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp hAunit).ne_zero
  have hcramer : A.det • x = A.cramer (fun _ => 1) := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr hAunit
    rw [Matrix.mulVec_smul, hAx, Matrix.mulVec_cramer]
  -- integer versions
  let Aℤ : Matrix (Option (Fin h)) (Option (Fin h)) ℤ := Matrix.of fun o p => rowZ f (zs o) p
  have hAcast : (Int.castRingHom ℝ).mapMatrix Aℤ = A := by
    ext o p
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Aℤ, A, Matrix.of_apply, eq_intCast]
    rw [row_eq_cast]
  have hdetcast : ((Aℤ.det : ℤ) : ℝ) = A.det := by
    rw [← hAcast]; exact RingHom.map_det (Int.castRingHom ℝ) Aℤ
  let cz : Option (Fin h) → ℤ := fun p => (Aℤ.updateCol p (fun _ => 1)).det
  have hcramcast : ∀ p, ((cz p : ℤ) : ℝ) = A.cramer (fun _ => 1) p := by
    intro p
    rw [Matrix.cramer_apply]
    have hm : A.updateCol p (fun _ => 1) =
        (Int.castRingHom ℝ).mapMatrix (Aℤ.updateCol p (fun _ => 1)) := by
      ext o q
      simp only [Matrix.updateCol_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
      split_ifs
      · simp
      · rw [← hAcast]; rfl
    rw [hm]
    exact RingHom.map_det (Int.castRingHom ℝ) _
  -- bounds
  have hbound : ∀ M : Matrix (Option (Fin h)) (Option (Fin h)) ℤ, (∀ o p, |M o p| ≤ 1) →
      |M.det| ≤ (h + 1).factorial := by
    intro M hM
    have h1 := Matrix.det_le (abv := AbsoluteValue.abs) (x := (1 : ℤ)) (A := M) (fun o p => hM o p)
    simp only [one_pow, nsmul_eq_mul, mul_one, AbsoluteValue.abs_apply] at h1
    simpa [Fintype.card_option] using h1
  have hAℤ1 : ∀ o p, |Aℤ o p| ≤ 1 := fun o p => rowZ_abs_le f (zs o) p
  have hUpd1 : ∀ p o q, |(Aℤ.updateCol p (fun _ => 1)) o q| ≤ 1 := by
    intro p o q
    simp only [Matrix.updateCol_apply]
    split_ifs
    · simp
    · exact hAℤ1 o q
  -- the integer point `y = |D| x`, `D = det A`
  let D : ℤ := Aℤ.det
  have hD : D ≠ 0 := by
    intro h0; apply hdet; rw [← hdetcast]; simp [D, h0]
  let ε : ℤ := if 0 < D then 1 else -1
  have hε1 : |ε| = 1 := by simp only [ε]; split_ifs <;> simp
  have hεD : 0 < ε * D := by
    simp only [ε]
    split_ifs with hp
    · simpa using hp
    · have : D < 0 := lt_of_le_of_ne (not_lt.mp hp) hD
      linarith
  let y : Option (Fin h) → ℤ := fun p => ε * cz p
  have hy : ∀ p, ((y p : ℤ) : ℝ) = ((ε * D : ℤ) : ℝ) * x p := by
    intro p
    have h := congrFun hcramer p
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [← hcramcast p, ← hdetcast] at h
    simp only [y]
    push_cast
    rw [← h]
    ring
  refine ⟨fun i => y (some i), y none, fun i => ?_, ?_, fun z => ?_⟩
  · show |ε * cz (some i)| ≤ _
    rw [abs_mul, hε1, one_mul]; exact hbound _ (hUpd1 _)
  · show |ε * cz none| ≤ _
    rw [abs_mul, hε1, one_mul]; exact hbound _ (hUpd1 _)
  · show f z = true ↔ y none ≤ ∑ i, y (some i) * bitZ z i
    have hpos : 0 < row f z ⬝ᵥ (fun p => ((y p : ℤ) : ℝ)) := by
      have hyx : (fun p => ((y p : ℤ) : ℝ)) = ((ε * D : ℤ) : ℝ) • x := by
        funext p; rw [hy p]; rfl
      rw [hyx, dotProduct_smul, smul_eq_mul]
      have h1 : (0 : ℝ) < ((ε * D : ℤ) : ℝ) := by exact_mod_cast hεD
      have h2 : (1 : ℝ) ≤ row f z ⬝ᵥ x := hx z
      nlinarith
    rw [row_dotProduct] at hpos
    have hsum : (∑ i, bit z i * ((y (some i) : ℤ) : ℝ)) =
        ((∑ i, y (some i) * bitZ z i : ℤ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [bit, bitZ]; split_ifs <;> simp
    have hpos' : 0 < sgn f z * (((∑ i, y (some i) * bitZ z i : ℤ) : ℝ) - ((y none : ℤ) : ℝ)) := by
      rw [← hsum]; exact hpos
    cases hfz : f z
    · rw [sgn_of_false hfz] at hpos'
      have hlt : ((∑ i, y (some i) * bitZ z i : ℤ) : ℝ) < ((y none : ℤ) : ℝ) := by linarith
      have hlt' : (∑ i, y (some i) * bitZ z i) < y none := by exact_mod_cast hlt
      constructor
      · intro h; exact absurd h Bool.false_ne_true
      · intro h; exact absurd h (not_le.mpr hlt')
    · rw [sgn_of_true hfz] at hpos'
      have hlt : ((y none : ℤ) : ℝ) < ((∑ i, y (some i) * bitZ z i : ℤ) : ℝ) := by linarith
      have hlt' : y none < (∑ i, y (some i) * bitZ z i) := by exact_mod_cast hlt
      exact ⟨fun _ => hlt'.le, fun _ => rfl⟩

end EpRigidity.ENP
