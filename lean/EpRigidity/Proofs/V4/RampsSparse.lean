import EpRigidity.Proofs.V4.TorusOps
import EpRigidity.Statements.S7Ramps

/-!
# Lemma 7.68 (sparsification)

Let `a, s ∈ ℤ_p^*`, `T[i,j] = [R_{a,b}(i) − R_{a,b}(j) ≥ c] − [0 ≥ c]` over `𝔽₂`, and let `t` be the
representative of `as` in `(−p/2, p/2)`. Then `D_s E_s T` has at most `8t²` nonzero entries.

Proof. Since `D_{−s}E_{−s} = −𝒮_{(−2s,−2s)} D_s E_s`, we may assume `t > 0`. Write
`pos(i) = R_{a,b}(i)`, so `pos(i + s) = pos(i) + t − p·[i wraps]`, where `i` *wraps* if
`pos(i) ≥ p − t`; there are at most `t` wrap indices. The matrix `X = E_s T` vanishes unless exactly
one of `i, j` wraps, so `X = [i wraps] X + [j wraps] X`. For a wrap row `i`, `X[i, ·]` is the
indicator of a set `{j : pos(j) ∈ U}` with `U` an interval below `p − t`, so it changes under
`j ↦ j + s` at most `2t` times; similarly for wrap columns. Hence `D_s X` has at most
`4 · t · 2t` nonzero entries.
-/

open Finset

set_option linter.unusedSectionVars false

namespace EpRigidity

namespace TP

/-! ## Counting -/

/-- For a downward closed `U ⊆ ℕ`, at most `t` points `v` have `v ∈ U` and `v + t ∉ U`. -/
theorem card_filter_jump_le (U : ℕ → Prop) [DecidablePred U] (hU : ∀ v w, w ≤ v → U v → U w)
    (t : ℕ) (S : Finset ℕ) : (S.filter fun v => U v ∧ ¬ U (v + t)).card ≤ t := by
  set F := S.filter fun v => U v ∧ ¬ U (v + t)
  rcases F.eq_empty_or_nonempty with h | h
  · rw [h]; simp
  · have hsub : F ⊆ Ico (F.min' h) (F.min' h + t) := by
      intro w hw
      have hm := F.min'_le w hw
      have hmF := F.min'_mem h
      simp only [F, mem_filter] at hw hmF
      rw [mem_Ico]
      refine ⟨hm, ?_⟩
      by_contra hc
      push Not at hc
      exact hmF.2.2 (hU _ _ hc hw.2.1)
    calc F.card ≤ (Ico (F.min' h) (F.min' h + t)).card := card_le_card hsub
      _ = t := by simp

/-- If at most `t` points leave `G` under a bijection `σ`, then at most `2t` points change. -/
theorem card_xor_le {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ι ≃ ι) (G : ι → Prop)
    [DecidablePred G] {t : ℕ} (h : (univ.filter fun j => G j ∧ ¬ G (σ j)).card ≤ t) :
    (univ.filter fun j => ¬ (G j ↔ G (σ j))).card ≤ 2 * t := by
  have e1 : (univ.filter fun j => ¬ (G j ↔ G (σ j))) =
      (univ.filter fun j => G j ∧ ¬ G (σ j)) ∪ (univ.filter fun j => ¬ G j ∧ G (σ j)) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_union]
    tauto
  have e2 : (univ.filter fun j => ¬ G j ∧ G (σ j)).card =
      (univ.filter fun j => G j ∧ ¬ G (σ j)).card := by
    have a1 : (univ.filter fun j => G (σ j)).card = (univ.filter G).card := by
      apply Finset.card_bij (fun j _ => σ j)
      · intro j hj
        simpa using hj
      · intro a _ b _ hab
        exact σ.injective hab
      · intro j hj
        exact ⟨σ.symm j, by simpa using hj, by simp⟩
    have a2 := Finset.card_filter_add_card_filter_not (s := univ.filter G) (fun j => G (σ j))
    have a3 := Finset.card_filter_add_card_filter_not (s := univ.filter fun j => G (σ j)) G
    simp only [Finset.filter_filter] at a2 a3
    have b1 : (univ.filter fun j => G (σ j) ∧ G j) = (univ.filter fun j => G j ∧ G (σ j)) := by
      ext j
      simp [and_comm]
    have b2 : (univ.filter fun j => G (σ j) ∧ ¬ G j) =
        (univ.filter fun j => ¬ G j ∧ G (σ j)) := by
      ext j
      simp [and_comm]
    rw [b1, b2] at a3
    omega
  rw [e1]
  calc _ ≤ (univ.filter fun j => G j ∧ ¬ G (σ j)).card +
        (univ.filter fun j => ¬ G j ∧ G (σ j)).card := card_union_le _ _
    _ ≤ 2 * t := by rw [e2]; omega

/-! ## The abstract support bound -/

/-- The indicator of a finset, as a ring element. -/
noncomputable def ind {ι : Type*} {R : Type*} [Zero R] [One R] (S : Finset ι) (i : ι) : R :=
  @ite R (i ∈ S) (Classical.propDecidable _) 1 0

theorem ind_mul_ne_zero {ι : Type*} {R : Type*} [CommRing R] {S : Finset ι} {i : ι} {x : R}
    (h : ind S i * x ≠ 0) : i ∈ S ∧ x ≠ 0 := by
  unfold ind at h
  by_cases hi : i ∈ S
  · rw [if_pos hi, one_mul] at h
    exact ⟨hi, h⟩
  · rw [if_neg hi, zero_mul] at h
    exact absurd rfl h

variable {p : ℕ} [NeZero p]

theorem tnnz_le_card {R : Type*} [Zero R] {X : TMat p R} {S : Finset (ZMod p × ZMod p)}
    (h : ∀ i j, X i j ≠ 0 → (i, j) ∈ S) : tnnz X ≤ S.card := by
  classical
  unfold tnnz
  exact card_le_card fun ij hij => h ij.1 ij.2 (mem_filter.mp hij).2

/-- If `X = [i ∈ W] X + [j ∈ W] X` with `|W| ≤ t`, and every row and every column indexed by `W`
changes at most `2t` times under the step `s`, then `D_s X` has at most `8t²` nonzero entries. -/
theorem tnnz_opD_le {R : Type*} [CommRing R] [DecidableEq R] (s : ZMod p) (X : TMat p R)
    (Wr : Finset (ZMod p)) (t : ℕ) (hWr : Wr.card ≤ t)
    (hsplit : ∀ i j, X i j = ind Wr i * X i j + ind Wr j * X i j)
    (hrow : ∀ i ∈ Wr, (univ.filter fun j => X i j ≠ X i (j + s)).card ≤ 2 * t)
    (hcol : ∀ j ∈ Wr, (univ.filter fun i => X i j ≠ X (i + s) j).card ≤ 2 * t) :
    tnnz (opD s X) ≤ 8 * t ^ 2 := by
  classical
  set Zr : ZMod p → Finset (ZMod p) := fun i => univ.filter fun j => X i j ≠ X i (j + s)
  set Zc : ZMod p → Finset (ZMod p) := fun j => univ.filter fun i => X i j ≠ X (i + s) j
  set Sa := Wr.biUnion fun i => (Zr i).image fun j => (i, j)
  set Sb := Wr.biUnion fun i => (Zr i).image fun j => (i - s, j)
  set Sc := Wr.biUnion fun j => (Zc j).image fun i => (i, j)
  set Sd := Wr.biUnion fun j => (Zc j).image fun i => (i, j - s)
  have key : ∀ i j, opD s X i j = ind Wr i * (X i j - X i (j + s)) -
      ind Wr (i + s) * (X (i + s) j - X (i + s) (j + s)) + ind Wr j * (X i j - X (i + s) j) -
      ind Wr (j + s) * (X i (j + s) - X (i + s) (j + s)) := by
    intro i j
    rw [opD_apply]
    linear_combination hsplit i j - hsplit i (j + s) - hsplit (i + s) j + hsplit (i + s) (j + s)
  have hsub : ∀ i j, opD s X i j ≠ 0 → (i, j) ∈ Sa ∪ Sb ∪ Sc ∪ Sd := by
    intro i j hne
    rw [key] at hne
    simp only [mem_union]
    by_cases h1 : ind Wr i * (X i j - X i (j + s)) = 0
    · by_cases h2 : ind Wr (i + s) * (X (i + s) j - X (i + s) (j + s)) = 0
      · by_cases h3 : ind Wr j * (X i j - X (i + s) j) = 0
        · have h4 : ind Wr (j + s) * (X i (j + s) - X (i + s) (j + s)) ≠ 0 := by
            intro h4
            apply hne
            rw [h1, h2, h3, h4]
            ring
          obtain ⟨hw, hx⟩ := ind_mul_ne_zero h4
          right
          refine mem_biUnion.mpr ⟨j + s, hw, mem_image.mpr ⟨i, ?_, by simp⟩⟩
          simp only [Zc, mem_filter, mem_univ, true_and]
          exact sub_ne_zero.mp hx
        · obtain ⟨hw, hx⟩ := ind_mul_ne_zero h3
          left; right
          refine mem_biUnion.mpr ⟨j, hw, mem_image.mpr ⟨i, ?_, rfl⟩⟩
          simp only [Zc, mem_filter, mem_univ, true_and]
          exact sub_ne_zero.mp hx
      · obtain ⟨hw, hx⟩ := ind_mul_ne_zero h2
        left; left; right
        refine mem_biUnion.mpr ⟨i + s, hw, mem_image.mpr ⟨j, ?_, by simp⟩⟩
        simp only [Zr, mem_filter, mem_univ, true_and]
        exact sub_ne_zero.mp hx
    · obtain ⟨hw, hx⟩ := ind_mul_ne_zero h1
      left; left; left
      refine mem_biUnion.mpr ⟨i, hw, mem_image.mpr ⟨j, ?_, rfl⟩⟩
      simp only [Zr, mem_filter, mem_univ, true_and]
      exact sub_ne_zero.mp hx
  have bound : ∀ (Z : ZMod p → Finset (ZMod p)) (f : ZMod p → ZMod p → ZMod p × ZMod p),
      (∀ i ∈ Wr, (Z i).card ≤ 2 * t) →
      (Wr.biUnion fun i => (Z i).image (f i)).card ≤ 2 * t ^ 2 := by
    intro Z f hZ
    calc _ ≤ ∑ i ∈ Wr, ((Z i).image (f i)).card := card_biUnion_le
      _ ≤ ∑ i ∈ Wr, (Z i).card := sum_le_sum fun i _ => card_image_le
      _ ≤ ∑ _i ∈ Wr, 2 * t := sum_le_sum hZ
      _ = Wr.card * (2 * t) := by rw [sum_const, smul_eq_mul]
      _ ≤ t * (2 * t) := Nat.mul_le_mul_right _ hWr
      _ = 2 * t ^ 2 := by ring
  have ha : Sa.card ≤ 2 * t ^ 2 := bound Zr (fun i j => (i, j)) hrow
  have hb : Sb.card ≤ 2 * t ^ 2 := bound Zr (fun i j => (i - s, j)) hrow
  have hc : Sc.card ≤ 2 * t ^ 2 := bound Zc (fun j i => (i, j)) hcol
  have hd : Sd.card ≤ 2 * t ^ 2 := bound Zc (fun j i => (i, j - s)) hcol
  calc tnnz (opD s X) ≤ (Sa ∪ Sb ∪ Sc ∪ Sd).card := tnnz_le_card hsub
    _ ≤ Sa.card + Sb.card + Sc.card + Sd.card := by
      have u1 := card_union_le (Sa ∪ Sb ∪ Sc) Sd
      have u2 := card_union_le (Sa ∪ Sb) Sc
      have u3 := card_union_le Sa Sb
      omega
    _ ≤ 8 * t ^ 2 := by omega

/-! ## Ramps -/

section Ramp

variable (a b : ZMod p)

/-- `pos(i) = R_{a,b}(i) = (a i + b) mod p`. -/
def posR (i : ZMod p) : ℕ := (a * i + b).val

theorem posR_lt (i : ZMod p) : posR a b i < p := ZMod.val_lt _

theorem posR_injective (hp : p.Prime) (ha : a ≠ 0) : Function.Injective (posR a b) := by
  haveI := Fact.mk hp
  intro i j h
  have h1 : a * i + b = a * j + b := ZMod.val_injective p h
  exact mul_left_cancel₀ ha (add_right_cancel h1)

variable {a b}
variable {s : ZMod p} {t : ℕ}

theorem posR_add (ht : t < p) (hts : ((t : ℕ) : ZMod p) = a * s) (i : ZMod p) :
    posR a b (i + s) = (posR a b i + t) % p := by
  unfold posR
  rw [show a * (i + s) + b = (a * i + b) + ((t : ℕ) : ZMod p) by rw [hts]; ring, ZMod.val_add,
    ZMod.val_natCast, Nat.mod_eq_of_lt ht]

theorem posR_add_of_lt (ht : t < p) (hts : ((t : ℕ) : ZMod p) = a * s) {i : ZMod p}
    (h : posR a b i + t < p) : posR a b (i + s) = posR a b i + t := by
  rw [posR_add ht hts, Nat.mod_eq_of_lt h]

theorem posR_add_of_le (ht : t < p) (hts : ((t : ℕ) : ZMod p) = a * s) {i : ZMod p}
    (h : p ≤ posR a b i + t) : posR a b (i + s) + p = posR a b i + t := by
  rw [posR_add ht hts]
  have h2 := posR_lt a b i
  rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The real value of `pos(i + s)`. -/
theorem posR_add_real (ht : t < p) (hts : ((t : ℕ) : ZMod p) = a * s) (i : ZMod p) :
    (posR a b (i + s) : ℝ) = posR a b i + t - if p ≤ posR a b i + t then (p : ℝ) else 0 := by
  by_cases h : p ≤ posR a b i + t
  · rw [if_pos h]
    have := posR_add_of_le ht hts h
    have h' : ((posR a b (i + s) + p : ℕ) : ℝ) = ((posR a b i + t : ℕ) : ℝ) := by rw [this]
    push_cast at h'
    linarith
  · rw [if_neg h, posR_add_of_lt ht hts (by omega)]
    push_cast
    ring

/-- The matrix `T[i,j] = [R(i) − R(j) ≥ c] − [0 ≥ c]` over `𝔽₂`. -/
noncomputable def sparseT (a b : ZMod p) (c : ℝ) : TMat p (ZMod 2) :=
  Matrix.of fun i j => (if c ≤ rampZ a b i - rampZ a b j then 1 else 0) - (if c ≤ 0 then 1 else 0)

/-- The wrap indices `pos(i) ≥ p − t`. -/
def wrapSet (a b : ZMod p) (t : ℕ) : Finset (ZMod p) := univ.filter fun i => p ≤ posR a b i + t

theorem card_wrapSet_le (hp : p.Prime) (ha : a ≠ 0) : (wrapSet a b t).card ≤ t := by
  have hinj := posR_injective a b hp ha
  calc (wrapSet a b t).card = ((wrapSet a b t).image (posR a b)).card :=
        (card_image_of_injective _ hinj).symm
    _ ≤ (Ico (p - t) p).card := by
        apply card_le_card
        intro v hv
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
        simp only [wrapSet, mem_filter, mem_univ, true_and] at hi
        have := posR_lt a b i
        rw [mem_Ico]
        omega
    _ ≤ t := by simp; omega

theorem rampZ_eq_posR (i : ZMod p) : rampZ a b i = (posR a b i : ℝ) := rfl

theorem opE_sparseT (c : ℝ) (i j : ZMod p) :
    opE s (sparseT a b c) i j =
      (if c ≤ (posR a b i : ℝ) - posR a b j then 1 else 0) -
        (if c ≤ (posR a b (i + s) : ℝ) - posR a b (j + s) then 1 else 0) := by
  have h : opE s (sparseT a b c) i j =
      (if c ≤ rampZ a b i - rampZ a b j then 1 else 0) -
        (if c ≤ rampZ a b (i + s) - rampZ a b (j + s) then 1 else 0) := by
    simp only [opE_apply, sparseT, Matrix.of_apply]
    ring
  rw [h]
  rfl

theorem zmod2_ite_sub_ite_of_imp {A B : Prop} [Decidable A] [Decidable B] (h : B → A) :
    ((if A then 1 else 0) - (if B then 1 else 0) : ZMod 2) = if A ∧ ¬ B then 1 else 0 := by
  by_cases hB : B
  · rw [if_pos hB, if_pos (h hB), if_neg (fun h' => h'.2 hB), sub_self]
  · rw [if_neg hB, sub_zero]
    by_cases hA : A
    · rw [if_pos hA, if_pos ⟨hA, hB⟩]
    · rw [if_neg hA, if_neg (fun h' => hA h'.1)]

theorem zmod2_ite_sub_ite_of_imp' {A B : Prop} [Decidable A] [Decidable B] (h : A → B) :
    ((if A then 1 else 0) - (if B then 1 else 0) : ZMod 2) = if ¬ A ∧ B then 1 else 0 := by
  by_cases hA : A
  · rw [if_pos hA, if_pos (h hA), if_neg (fun h' => h'.1 hA), sub_self]
  · rw [if_neg hA, zero_sub]
    by_cases hB : B
    · rw [if_pos hB, if_pos ⟨hA, hB⟩]
      decide
    · rw [if_neg hB, if_neg (fun h' => hB h'.2), neg_zero]

/-- `E_s T` vanishes unless exactly one of `i, j` wraps. -/
theorem opE_sparseT_eq_zero (ht : t < p) (hts : ((t : ℕ) : ZMod p) = a * s) (c : ℝ)
    {i j : ZMod p} (h : i ∈ wrapSet a b t ↔ j ∈ wrapSet a b t) :
    opE s (sparseT a b c) i j = 0 := by
  rw [opE_sparseT, posR_add_real ht hts, posR_add_real ht hts]
  simp only [wrapSet, mem_filter, mem_univ, true_and] at h
  by_cases hi : p ≤ posR a b i + t
  · rw [if_pos hi, if_pos (h.mp hi)]
    rw [show (posR a b i : ℝ) + t - p - (posR a b j + t - p) = posR a b i - posR a b j by ring,
      sub_self]
  · rw [if_neg hi, if_neg (fun h' => hi (h.mpr h'))]
    rw [show (posR a b i : ℝ) + t - 0 - (posR a b j + t - 0) = posR a b i - posR a b j by ring,
      sub_self]

/-- A wrap row of `E_s T`. -/
theorem opE_sparseT_row (ht : t < p) (hts : ((t : ℕ) : ZMod p) = a * s) (c : ℝ)
    {i : ZMod p} (hi : i ∈ wrapSet a b t) (j : ZMod p) :
    opE s (sparseT a b c) i j =
      if posR a b j + t < p ∧ c ≤ (posR a b i : ℝ) - posR a b j ∧
        ¬ c ≤ (posR a b i : ℝ) - posR a b j - p then 1 else 0 := by
  by_cases hj : posR a b j + t < p
  · rw [opE_sparseT, posR_add_real ht hts, posR_add_real ht hts]
    simp only [wrapSet, mem_filter, mem_univ, true_and] at hi
    rw [if_pos hi, if_neg (show ¬ p ≤ posR a b j + t by omega),
      show (posR a b i : ℝ) + t - p - (posR a b j + t - 0) = posR a b i - posR a b j - p by ring,
      zmod2_ite_sub_ite_of_imp (fun h => by linarith)]
    simp only [hj, true_and]
  · rw [opE_sparseT_eq_zero ht hts c (j := j) ?_, if_neg (fun h => hj h.1)]
    simp only [wrapSet, mem_filter, mem_univ, true_and] at hi ⊢
    exact ⟨fun _ => by omega, fun _ => hi⟩

/-- A wrap column of `E_s T`. -/
theorem opE_sparseT_col (ht : t < p) (hts : ((t : ℕ) : ZMod p) = a * s) (c : ℝ)
    {j : ZMod p} (hj : j ∈ wrapSet a b t) (i : ZMod p) :
    opE s (sparseT a b c) i j =
      if posR a b i + t < p ∧ (posR a b i : ℝ) - posR a b j < c ∧
        c ≤ (posR a b i : ℝ) - posR a b j + p then 1 else 0 := by
  by_cases hi : posR a b i + t < p
  · rw [opE_sparseT, posR_add_real ht hts, posR_add_real ht hts]
    simp only [wrapSet, mem_filter, mem_univ, true_and] at hj
    rw [if_neg (show ¬ p ≤ posR a b i + t by omega), if_pos hj,
      show (posR a b i : ℝ) + t - 0 - (posR a b j + t - p) = posR a b i - posR a b j + p by ring,
      zmod2_ite_sub_ite_of_imp' (fun h => by linarith)]
    simp only [hi, true_and, not_le]
  · rw [opE_sparseT_eq_zero ht hts c (i := i) ?_, if_neg (fun h => hi h.1)]
    simp only [wrapSet, mem_filter, mem_univ, true_and] at hj ⊢
    exact ⟨fun _ => hj, fun _ => by omega⟩

/-- The rows and columns of `E_s T` change at most `2t` times under `j ↦ j + s`. -/
theorem card_change_le (hp : p.Prime) (ha : a ≠ 0) (ht : t < p)
    (hts : ((t : ℕ) : ZMod p) = a * s) (Up Lo : ℕ → Prop) [DecidablePred Up] [DecidablePred Lo]
    (hUp : ∀ v w, w ≤ v → Up v → Up w) (hLo : ∀ v w, v ≤ w → Lo v → Lo w) :
    (univ.filter fun j : ZMod p =>
      ¬ ((posR a b j + t < p ∧ Up (posR a b j) ∧ Lo (posR a b j)) ↔
        (posR a b (j + s) + t < p ∧ Up (posR a b (j + s)) ∧ Lo (posR a b (j + s))))).card ≤
      2 * t := by
  classical
  have hS1 : (univ.filter fun j : ZMod p =>
      (posR a b j + t < p ∧ Up (posR a b j) ∧ Lo (posR a b j)) ∧
        ¬ (posR a b (j + s) + t < p ∧ Up (posR a b (j + s)) ∧ Lo (posR a b (j + s)))).card ≤ t := by
    let U : ℕ → Prop := fun v => v + t < p ∧ Up v
    have hU : ∀ v w, w ≤ v → U v → U w := fun v w hwv hv => ⟨by omega, hUp v w hwv hv.2⟩
    rw [← card_image_of_injective _ (posR_injective a b hp ha)]
    refine le_trans (card_le_card ?_) (card_filter_jump_le U hU t (univ.image (posR a b)))
    intro v hv
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := (mem_filter.mp hj).2
    rw [posR_add_of_lt ht hts h1] at h4
    refine mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _), ⟨h1, h2⟩, ?_⟩
    rintro ⟨h5, h6⟩
    exact h4 ⟨h5, h6, hLo _ _ (by omega) h3⟩
  have h := card_xor_le (Equiv.addRight s)
    (fun j : ZMod p => posR a b j + t < p ∧ Up (posR a b j) ∧ Lo (posR a b j)) (t := t)
    hS1
  exact h

/-- The case `0 < t`. -/
theorem tnnz_sparse_pos (hp : p.Prime) (ha : a ≠ 0) (ht : t < p)
    (hts : ((t : ℕ) : ZMod p) = a * s) (c : ℝ) :
    tnnz (opD s (opE s (sparseT a b c))) ≤ 8 * t ^ 2 := by
  classical
  apply tnnz_opD_le s _ (wrapSet a b t) t (card_wrapSet_le hp ha)
  · intro i j
    by_cases hi : i ∈ wrapSet a b t <;> by_cases hj : j ∈ wrapSet a b t
    · rw [opE_sparseT_eq_zero ht hts c (iff_of_true hi hj)]
      simp
    · simp [ind, hi, hj]
    · simp [ind, hi, hj]
    · rw [opE_sparseT_eq_zero ht hts c (iff_of_false hi hj)]
      simp
  · intro i hi
    have h := card_change_le (b := b) hp ha ht hts (fun v => c ≤ (posR a b i : ℝ) - v)
      (fun v => ¬ c ≤ (posR a b i : ℝ) - v - p)
      (fun v w hwv h => by
        have : (w : ℝ) ≤ v := by exact_mod_cast hwv
        linarith)
      (fun v w hvw h h' => by
        have : (v : ℝ) ≤ w := by exact_mod_cast hvw
        exact h (by linarith))
    refine le_trans (le_of_eq ?_) h
    congr 1
    ext j
    simp only [mem_filter, mem_univ, true_and, opE_sparseT_row ht hts c hi]
    constructor
    · intro hne hiff
      apply hne
      by_cases hG : posR a b j + t < p ∧ c ≤ (posR a b i : ℝ) - posR a b j ∧
          ¬ c ≤ (posR a b i : ℝ) - posR a b j - p
      · rw [if_pos hG, if_pos (hiff.mp hG)]
      · rw [if_neg hG, if_neg (fun h' => hG (hiff.mpr h'))]
    · intro hiff hne
      apply hiff
      constructor
      · intro hG
        by_contra hG'
        rw [if_pos hG, if_neg hG'] at hne
        exact absurd hne (by decide)
      · intro hG'
        by_contra hG
        rw [if_neg hG, if_pos hG'] at hne
        exact absurd hne (by decide)
  · intro j hj
    have h := card_change_le (b := b) hp ha ht hts (fun v => (v : ℝ) - posR a b j < c)
      (fun v => c ≤ (v : ℝ) - posR a b j + p)
      (fun v w hwv h => by
        have : (w : ℝ) ≤ v := by exact_mod_cast hwv
        linarith)
      (fun v w hvw h => by
        have : (v : ℝ) ≤ w := by exact_mod_cast hvw
        linarith)
    refine le_trans (le_of_eq ?_) h
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and, opE_sparseT_col ht hts c hj]
    constructor
    · intro hne hiff
      apply hne
      by_cases hG : posR a b i + t < p ∧ (posR a b i : ℝ) - posR a b j < c ∧
          c ≤ (posR a b i : ℝ) - posR a b j + p
      · rw [if_pos hG, if_pos (hiff.mp hG)]
      · rw [if_neg hG, if_neg (fun h' => hG (hiff.mpr h'))]
    · intro hiff hne
      apply hiff
      constructor
      · intro hG
        by_contra hG'
        rw [if_pos hG, if_neg hG'] at hne
        exact absurd hne (by decide)
      · intro hG'
        by_contra hG
        rw [if_neg hG, if_pos hG'] at hne
        exact absurd hne (by decide)

end Ramp

/-- `D_{−s} E_{−s} = −𝒮_{(−2s,−2s)} D_s E_s`. -/
theorem opDE_neg {R : Type*} [CommRing R] (s : ZMod p) (X : TMat p R) :
    opD (-s) (opE (-s) X) = -(shift (-(2 * s)) (-(2 * s)) (opD s (opE s X))) := by
  refine Matrix.ext fun i j => ?_
  simp only [opD_apply, opE_apply, shift_apply, Matrix.neg_apply]
  ring_nf

end TP

open TP

/-- **Lemma 7.68.** -/
theorem nc_lem_sparse_holds : nc_lem_sparse := by
  intro p _ hp hp3 a s b c ha hs t hts ht2
  have hT : (fun i j : ZMod p =>
      ((if c ≤ rampZ a b i - rampZ a b j then 1 else 0) - (if c ≤ 0 then 1 else 0) : ZMod 2)) =
      sparseT a b c := rfl
  rw [hT]
  haveI := Fact.mk hp
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero] at hts
    exact mul_ne_zero ha hs hts.symm
  rcases lt_or_gt_of_ne ht0 with hneg | hpos
  · -- `t < 0`: use the step `−s`
    have hts' : (((-t).toNat : ℕ) : ZMod p) = a * (-s) := by
      have : ((-t).toNat : ℤ) = -t := Int.toNat_of_nonneg (by omega)
      rw [show (((-t).toNat : ℕ) : ZMod p) = (((-t).toNat : ℤ) : ZMod p) by push_cast; rfl, this]
      push_cast
      rw [hts]
      ring
    have hlt : (-t).toNat < p := by
      have : |t| = -t := abs_of_neg hneg
      omega
    have h := tnnz_sparse_pos (b := b) hp ha hlt hts' c
    rw [opDE_neg, tnnz_neg, tnnz_shift] at h
    calc _ ≤ ((8 * (-t).toNat ^ 2 : ℕ) : ℤ) := by exact_mod_cast h
      _ = 8 * t ^ 2 := by
        have : ((-t).toNat : ℤ) = -t := Int.toNat_of_nonneg (by omega)
        push_cast
        rw [this]
        ring
  · have hts' : ((t.toNat : ℕ) : ZMod p) = a * s := by
      have : (t.toNat : ℤ) = t := Int.toNat_of_nonneg (by omega)
      rw [show ((t.toNat : ℕ) : ZMod p) = ((t.toNat : ℤ) : ZMod p) by push_cast; rfl, this, hts]
    have hlt : t.toNat < p := by
      have : |t| = t := abs_of_pos hpos
      omega
    have h := tnnz_sparse_pos (b := b) hp ha hlt hts' c
    calc _ ≤ ((8 * t.toNat ^ 2 : ℕ) : ℤ) := by exact_mod_cast h
      _ = 8 * t ^ 2 := by
        have : (t.toNat : ℤ) = t := Int.toNat_of_nonneg (by omega)
        push_cast
        rw [this]


end EpRigidity
