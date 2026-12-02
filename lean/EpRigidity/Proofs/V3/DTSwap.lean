import EpRigidity.Defs.ModThr
import Mathlib

/-!
# Theorem 7.59, part 1: the swap formula and the cells of a gate

For `i ∉ x`, `j ∈ x` the swap `x^{ij}` changes `⟨u, x⟩` by `u(i) - u(j)` and the level by
`y_i - y_j`. A gate with cut `d = t(y) - ⟨u, x⟩` jumps by `[d ≤ u(i) - u(j)] - [d ≤ 0]`
(`jump_active`); this vanishes when `|d| > 2τ‖u‖₂` and `u` is `τ`-flat (`jump_inactive`). The jump
depends on `d` only through the *cell* `rankAt u d = #{δ ∈ Δ(u) : d ≤ δ}`, where
`Δ(u) = {u(i) - u(j)}` has at most `k²` elements (`le_iff_rankAt`). Hence the swap answers at `x`
are determined by the code of the active gates with their cells and by `S(x, y)`
(`swapPat_eq`), and at level `0` they determine `y` up to complement (`eq_of_swapPat_eq`).
-/

open Finset

namespace EpRigidity

namespace DT

variable {k : ℕ}

/-! ## Swaps -/

theorem bswap_ne {x : BVec k} {i j : Fin k} (hi : x i = 0) (hj : x j = 1) : i ≠ j := by
  rintro rfl
  rw [hi] at hj
  exact absurd hj (by decide)

theorem bswap_apply_left (x : BVec k) (i j : Fin k) : bswap x i j i = 1 := by
  simp [bswap]

theorem bswap_apply_right (x : BVec k) {i j : Fin k} (hij : i ≠ j) : bswap x i j j = 0 := by
  simp [bswap, Ne.symm hij]

theorem bswap_apply_other (x : BVec k) {i j l : Fin k} (hli : l ≠ i) (hlj : l ≠ j) :
    bswap x i j l = x l := by
  simp [bswap, hli, hlj]

theorem bval_bswap {x : BVec k} {i j : Fin k} (hi : x i = 0) (hj : x j = 1) (l : Fin k) :
    bval (bswap x i j) l = bval x l + (if l = i then 1 else 0) - (if l = j then 1 else 0) := by
  have hij := bswap_ne hi hj
  by_cases hli : l = i
  · subst hli
    simp [bval, bswap_apply_left, hi, hij]
  · by_cases hlj : l = j
    · subst hlj
      simp [bval, bswap_apply_right x hij, hj, hli]
    · simp [bval, bswap_apply_other x hli hlj, hli, hlj]

theorem inner_bswap (u : Fin k → ℝ) {x : BVec k} {i j : Fin k} (hi : x i = 0) (hj : x j = 1) :
    ∑ l, u l * bval (bswap x i j) l = ∑ l, u l * bval x l + u i - u j := by
  simp only [bval_bswap hi hj, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem ip_bswap {x y : BVec k} {i j : Fin k} (hi : x i = 0) (hj : x j = 1) :
    ip (bswap x i j) y + (y j : ℕ) = ip x y + (y i : ℕ) := by
  have hij := bswap_ne hi hj
  have h : ∀ l, ((bswap x i j l : ℕ) * (y l : ℕ)) + (if l = j then (y l : ℕ) else 0) =
      (x l : ℕ) * (y l : ℕ) + (if l = i then (y l : ℕ) else 0) := by
    intro l
    by_cases hli : l = i
    · subst hli
      simp [bswap_apply_left, hi, hij]
    · by_cases hlj : l = j
      · subst hlj
        simp [bswap_apply_right x hij, hj, hli]
      · simp [bswap_apply_other x hli hlj, hli, hlj]
  have := Finset.sum_congr rfl fun l (_ : l ∈ (Finset.univ : Finset (Fin k))) => h l
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    at this
  simpa [ip] using this

/-- At level `0`, the swap `x^{ij}` is at level `0` exactly when `y_i = y_j`. -/
theorem IPq_bswap_iff {q : ℕ} (hq : 2 ≤ q) {x y : BVec k} {i j : Fin k} (hi : x i = 0)
    (hj : x j = 1) (h0 : IPq q x y) : IPq q (bswap x i j) y ↔ y i = y j := by
  have hip := ip_bswap (y := y) hi hj
  unfold IPq at h0 ⊢
  rw [← Nat.dvd_iff_mod_eq_zero] at h0 ⊢
  have hq1 : ¬ q ∣ 1 := fun h => by have := Nat.le_of_dvd one_pos h; omega
  rcases Fin.exists_fin_two.mp ⟨y i, rfl⟩ with hyi | hyi <;>
    rcases Fin.exists_fin_two.mp ⟨y j, rfl⟩ with hyj | hyj <;>
    rw [hyi, hyj] at hip <;> rw [hyi, hyj] <;>
    simp only [Fin.val_zero, Fin.val_one, add_zero] at hip
  · rw [hip]
    exact iff_of_true h0 rfl
  · refine iff_of_false (fun h => hq1 ?_) (by decide)
    have h0' : q ∣ ip (bswap x i j) y + 1 := by rw [hip]; exact h0
    exact (Nat.dvd_add_right h).mp h0'
  · refine iff_of_false (fun h => hq1 ?_) (by decide)
    rw [hip] at h
    exact (Nat.dvd_add_right h0).mp h
  · have : ip (bswap x i j) y = ip x y := by omega
    rw [this]
    exact iff_of_true h0 rfl

/-! ## Cells -/

/-- The differences `u(i) - u(j)` (including `0`). -/
noncomputable def diffs (u : Fin k → ℝ) : Finset ℝ := univ.image fun p : Fin k × Fin k => u p.1 - u p.2

/-- The cell of a cut `v`: the number of differences `δ ≥ v`. -/
noncomputable def rankAt (u : Fin k → ℝ) (v : ℝ) : ℕ := ((diffs u).filter fun δ => v ≤ δ).card

theorem le_iff_rankAt {u : Fin k → ℝ} {v : ℝ} (hv : v ∈ diffs u) (d : ℝ) :
    d ≤ v ↔ rankAt u v ≤ rankAt u d := by
  constructor
  · intro h
    apply Finset.card_le_card
    intro δ hδ
    simp only [Finset.mem_filter] at hδ ⊢
    exact ⟨hδ.1, h.trans hδ.2⟩
  · intro h
    by_contra hlt
    push Not at hlt
    have hss : (diffs u).filter (fun δ => d ≤ δ) ⊂ (diffs u).filter (fun δ => v ≤ δ) := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨v, by simp [hv], by simp [not_le.mpr hlt]⟩
      · intro δ hδ
        simp only [Finset.mem_filter] at hδ ⊢
        exact ⟨hδ.1, hlt.le.trans hδ.2⟩
    have := Finset.card_lt_card hss
    unfold rankAt at h
    omega

theorem rankAt_le (u : Fin k → ℝ) (d : ℝ) : rankAt u d ≤ k ^ 2 := by
  unfold rankAt
  calc _ ≤ (diffs u).card := Finset.card_filter_le _ _
    _ ≤ (Finset.univ : Finset (Fin k × Fin k)).card := Finset.card_image_le
    _ = k ^ 2 := by simp [sq]

/-! ## Gates -/

/-- The cut `d = t(y) - ⟨u, x⟩`. -/
def cut (g : DirGate k) (x y : BVec k) : ℝ := g.t y - ∑ i, g.u i * bval x i

/-- `‖u‖₂`. -/
noncomputable def nrm (u : Fin k → ℝ) : ℝ := Real.sqrt (∑ j, u j ^ 2)

theorem fires_iff_cut (g : DirGate k) (x y : BVec k) : g.fires x y ↔ cut g x y ≤ 0 := by
  unfold DirGate.fires cut
  constructor <;> intro h <;> linarith

theorem fires_bswap_iff (g : DirGate k) {x y : BVec k} {i j : Fin k} (hi : x i = 0)
    (hj : x j = 1) : g.fires (bswap x i j) y ↔ cut g x y ≤ g.u i - g.u j := by
  unfold DirGate.fires cut
  rw [inner_bswap g.u hi hj]
  constructor <;> intro h <;> linarith

/-- The jump of a gate in cell `r`. -/
noncomputable def jumpZ (m : ℕ) (u : Fin k → ℝ) (r : ℕ) (i j : Fin k) : ZMod m :=
  (if rankAt u (u i - u j) ≤ r then 1 else 0) - (if rankAt u 0 ≤ r then 1 else 0)

open Classical in
/-- **Swap formula**: the jump of a gate is a function of its cell. -/
theorem jump_active (m : ℕ) (g : DirGate k) {x y : BVec k} {i j : Fin k} (hi : x i = 0)
    (hj : x j = 1) :
    (if g.fires (bswap x i j) y then (1 : ZMod m) else 0) - (if g.fires x y then 1 else 0) =
      jumpZ m g.u (rankAt g.u (cut g x y)) i j := by
  have h1 : g.u i - g.u j ∈ diffs g.u := mem_image.mpr ⟨(i, j), mem_univ _, rfl⟩
  have h0 : (0 : ℝ) ∈ diffs g.u := mem_image.mpr ⟨(i, i), mem_univ _, sub_self _⟩
  have e1 : g.fires (bswap x i j) y ↔ rankAt g.u (g.u i - g.u j) ≤ rankAt g.u (cut g x y) := by
    rw [fires_bswap_iff g hi hj, le_iff_rankAt h1]
  have e0 : g.fires x y ↔ rankAt g.u 0 ≤ rankAt g.u (cut g x y) := by
    rw [fires_iff_cut, le_iff_rankAt h0]
  unfold jumpZ
  congr 1
  · by_cases a1 : g.fires (bswap x i j) y
    · rw [if_pos a1, if_pos (e1.mp a1)]
    · rw [if_neg a1, if_neg (fun h => a1 (e1.mpr h))]
  · by_cases a0 : g.fires x y
    · rw [if_pos a0, if_pos (e0.mp a0)]
    · rw [if_neg a0, if_neg (fun h => a0 (e0.mpr h))]

open Classical in
/-- Gates whose cut is far from `0` do not jump. -/
theorem jump_inactive (m : ℕ) (g : DirGate k) {τ : ℝ} (hflat : ∀ i, |g.u i| ≤ τ * nrm g.u)
    {x y : BVec k} {i j : Fin k} (hi : x i = 0) (hj : x j = 1)
    (hact : 2 * τ * nrm g.u < |cut g x y|) :
    (if g.fires (bswap x i j) y then (1 : ZMod m) else 0) - (if g.fires x y then 1 else 0) = 0 := by
  have hi' := abs_le.mp (hflat i)
  have hj' := abs_le.mp (hflat j)
  rcases lt_abs.mp hact with h | h
  · have n1 : ¬ g.fires (bswap x i j) y := by
      rw [fires_bswap_iff g hi hj]
      intro h'
      linarith
    have n0 : ¬ g.fires x y := by
      rw [fires_iff_cut]
      intro h'
      linarith
    rw [if_neg n1, if_neg n0, sub_zero]
  · have p1 : g.fires (bswap x i j) y := by
      rw [fires_bswap_iff g hi hj]
      linarith
    have p0 : g.fires x y := by
      rw [fires_iff_cut]
      linarith
    rw [if_pos p1, if_pos p0, sub_self]

/-! ## Circuits -/

variable {N m : ℕ}

open Classical in
/-- `S(x, y) = ∑_g c_g g(x, y)` in `ℤ_m`. -/
noncomputable def Sval (c : Fin N → ZMod m) (g : Fin N → DirGate k) (x y : BVec k) : ZMod m :=
  ∑ l, c l * (if (g l).fires x y then (1 : ZMod m) else 0)

theorem modDirTop_iff (A : Finset (ZMod m)) (c : Fin N → ZMod m) (g : Fin N → DirGate k)
    (x y : BVec k) : modDirTop m A c g x y ↔ Sval c g x y ∈ A := Iff.rfl

/-- The active gates: `|d_g| ≤ 2τ‖u_g‖₂`. -/
noncomputable def actSet (τ : ℝ) (g : Fin N → DirGate k) (x y : BVec k) : Finset (Fin N) :=
  univ.filter fun l => |cut (g l) x y| ≤ 2 * τ * nrm (g l).u

/-- The cell of a gate at `(x, y)`. -/
noncomputable def cellOf (g : DirGate k) (x y : BVec k) : Fin (k ^ 2 + 1) :=
  ⟨rankAt g.u (cut g x y), Nat.lt_succ_of_le (rankAt_le _ _)⟩

/-- The code: active gates with their cells. -/
noncomputable def code (τ : ℝ) (g : Fin N → DirGate k) (x y : BVec k) :
    Finset (Fin N × Fin (k ^ 2 + 1)) :=
  (actSet τ g x y).image fun l => (l, cellOf (g l) x y)

/-- The change of `S` under the swap `x^{ij}` predicted by a code. -/
noncomputable def dS (c : Fin N → ZMod m) (g : Fin N → DirGate k) (K : Finset (Fin N × Fin (k ^ 2 + 1)))
    (i j : Fin k) : ZMod m :=
  ∑ z ∈ K, c z.1 * jumpZ m (g z.1).u z.2 i j

theorem Sval_bswap (c : Fin N → ZMod m) (g : Fin N → DirGate k) {τ : ℝ}
    (hflat : ∀ l i, |(g l).u i| ≤ τ * nrm (g l).u) {x y : BVec k} {i j : Fin k} (hi : x i = 0)
    (hj : x j = 1) : Sval c g (bswap x i j) y = Sval c g x y + dS c g (code τ g x y) i j := by
  classical
  have hdiff : Sval c g (bswap x i j) y - Sval c g x y = ∑ l ∈ actSet τ g x y,
      c l * jumpZ m (g l).u (rankAt (g l).u (cut (g l) x y)) i j := by
    unfold Sval
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    rw [actSet, Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : |cut (g l) x y| ≤ 2 * τ * nrm (g l).u
    · rw [if_pos hl, jump_active m (g l) hi hj]
    · rw [if_neg hl, jump_inactive m (g l) (hflat l) hi hj (lt_of_not_ge hl), mul_zero]
  have himg : dS c g (code τ g x y) i j = ∑ l ∈ actSet τ g x y,
      c l * jumpZ m (g l).u (rankAt (g l).u (cut (g l) x y)) i j := by
    unfold dS code
    rw [Finset.sum_image]
    · rfl
    · intro l _ l' _ h
      exact congrArg Prod.fst h
  rw [himg, ← hdiff]
  ring

/-! ## Swap answers -/

open Classical in
/-- The swap answers `C(x^{ij}, y)` for `i ∉ x`, `j ∈ x`. -/
noncomputable def swapPat (A : Finset (ZMod m)) (c : Fin N → ZMod m) (g : Fin N → DirGate k)
    (x y : BVec k) : Finset (Fin k × Fin k) :=
  univ.filter fun p => x p.1 = 0 ∧ x p.2 = 1 ∧ modDirTop m A c g (bswap x p.1 p.2) y

/-- The swap answers predicted by a code and a value `s₀` of `S`. -/
noncomputable def patOf (A : Finset (ZMod m)) (c : Fin N → ZMod m) (g : Fin N → DirGate k) (x : BVec k)
    (K : Finset (Fin N × Fin (k ^ 2 + 1))) (s₀ : ZMod m) : Finset (Fin k × Fin k) :=
  (univ.filter fun p : Fin k × Fin k => x p.1 = 0 ∧ x p.2 = 1).filter
    fun p => s₀ + dS c g K p.1 p.2 ∈ A

theorem swapPat_eq (A : Finset (ZMod m)) (c : Fin N → ZMod m) (g : Fin N → DirGate k) {τ : ℝ}
    (hflat : ∀ l i, |(g l).u i| ≤ τ * nrm (g l).u) (x y : BVec k) :
    swapPat A c g x y = patOf A c g x (code τ g x y) (Sval c g x y) := by
  ext p
  simp only [swapPat, patOf, mem_filter, mem_univ, true_and, modDirTop_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, by rwa [Sval_bswap c g hflat h1 h2] at h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, by rwa [Sval_bswap c g hflat h1 h2]⟩

theorem fin2_eq {a b a' b' : Fin 2} (h : a = b ↔ a' = b') (ha : a = a') : b = b' := by
  revert h ha
  revert a b a' b'
  decide

/-- At level `0` the swap answers determine `y` up to complement. -/
theorem eq_of_swapPat_eq {q : ℕ} (hq : 2 ≤ q) (A : Finset (ZMod m)) (c : Fin N → ZMod m)
    (g : Fin N → DirGate k) {W : Set (BVec k × BVec k)} (hW : SwapClosed W)
    (hC : ∀ x y, (x, y) ∈ W → (modDirTop m A c g x y ↔ IPq q x y))
    {x y y' : BVec k} (hy : (x, y) ∈ W ∧ IPq q x y) (hy' : (x, y') ∈ W ∧ IPq q x y')
    {i₀ j₀ : Fin k} (hi₀ : x i₀ = 0) (hj₀ : x j₀ = 1)
    (hP : swapPat A c g x y = swapPat A c g x y') (h0 : y i₀ = y' i₀) : y = y' := by
  have key : ∀ i j, x i = 0 → x j = 1 → (y i = y j ↔ y' i = y' j) := by
    intro i j hi hj
    have hmem := congrArg (fun P => (i, j) ∈ P) hP
    simp only [swapPat, mem_filter, mem_univ, true_and, hi, hj] at hmem
    rw [hC _ _ (hW x y hy.1 i j hi hj), hC _ _ (hW x y' hy'.1 i j hi hj),
      IPq_bswap_iff hq hi hj hy.2, IPq_bswap_iff hq hi hj hy'.2] at hmem
    simpa using hmem
  have hcol : ∀ j, x j = 1 → y j = y' j := fun j hj => fin2_eq (key i₀ j hi₀ hj) h0
  funext l
  rcases Fin.exists_fin_two.mp ⟨x l, rfl⟩ with hl | hl
  · have := key l j₀ hl hj₀
    exact fin2_eq (eq_comm.trans (this.trans eq_comm)) (hcol j₀ hj₀)
  · exact hcol l hl

end DT

end EpRigidity
