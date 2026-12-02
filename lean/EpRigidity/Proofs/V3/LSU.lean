import Mathlib

/-!
# The `L·S·U` decomposition of a matrix over a field

Every matrix `M` over a field (rows and columns indexed by finite linear orders) is `L S U` with `L`
lower unitriangular, `U` upper unitriangular, and `S` with at most one nonzero entry in each row
and each column (`exists_LSU`). This is Gaussian elimination with downward row operations and
rightward column operations (the Bruhat decomposition for the rook monoid); it replaces the `LPU`
decomposition of invertible factors together with the reduction `M = P (I ⊕ 0) Q` in the proof of
Corollary 5.11.
-/

open Matrix

namespace EpRigidity

variable {K : Type*} [Field K]

/-- Lower unitriangular. -/
def LowerUni {ρ : Type*} [LinearOrder ρ] (L : Matrix ρ ρ K) : Prop :=
  ∀ i j, (i < j → L i j = 0) ∧ (i = j → L i j = 1)

/-- Upper unitriangular. -/
def UpperUni {γ : Type*} [LinearOrder γ] (U : Matrix γ γ K) : Prop :=
  ∀ i j, (j < i → U i j = 0) ∧ (i = j → U i j = 1)

/-- At most one nonzero entry in each row and each column. -/
def PartialMono {ρ γ : Type*} (S : Matrix ρ γ K) : Prop :=
  ∀ i j i' j', S i j ≠ 0 → S i' j' ≠ 0 → (i = i' ↔ j = j')

section Mul

variable {ρ : Type*} [Fintype ρ] [LinearOrder ρ]

theorem LowerUni.mul {A B : Matrix ρ ρ K} (hA : LowerUni A) (hB : LowerUni B) :
    LowerUni (A * B) := by
  intro i j
  constructor
  · intro hij
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro c _
    rcases lt_or_ge i c with hic | hci
    · rw [(hA i c).1 hic, zero_mul]
    · rcases lt_or_ge c j with hcj | hjc
      · rw [(hB c j).1 hcj, mul_zero]
      · exact absurd (lt_of_le_of_lt hjc (lt_of_le_of_lt hci hij)) (lt_irrefl _)
  · rintro rfl
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [(hA i i).2 rfl, (hB i i).2 rfl, one_mul]
    · intro c _ hc
      rcases lt_or_gt_of_ne hc with h | h
      · rw [(hB c i).1 h, mul_zero]
      · rw [(hA i c).1 h, zero_mul]
    · simp

theorem UpperUni.mul {A B : Matrix ρ ρ K} (hA : UpperUni A) (hB : UpperUni B) :
    UpperUni (A * B) := by
  intro i j
  constructor
  · intro hji
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro c _
    rcases lt_or_ge c i with hci | hic
    · rw [(hA i c).1 hci, zero_mul]
    · rcases lt_or_ge j c with hjc | hcj
      · rw [(hB c j).1 hjc, mul_zero]
      · exact absurd (lt_of_lt_of_le hji (le_trans hic hcj)) (lt_irrefl _)
  · rintro rfl
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [(hA i i).2 rfl, (hB i i).2 rfl, one_mul]
    · intro c _ hc
      rcases lt_or_gt_of_ne hc with h | h
      · rw [(hA i c).1 h, zero_mul]
      · rw [(hB c i).1 h, mul_zero]
    · simp

omit [Fintype ρ] in
theorem lowerUni_one : LowerUni (1 : Matrix ρ ρ K) := fun i j =>
  ⟨fun h => by rw [Matrix.one_apply, if_neg (ne_of_lt h)], fun h => by rw [h, Matrix.one_apply_eq]⟩

omit [Fintype ρ] in
theorem upperUni_one : UpperUni (1 : Matrix ρ ρ K) := fun i j =>
  ⟨fun h => by rw [Matrix.one_apply, if_neg (ne_of_gt h)], fun h => by rw [h, Matrix.one_apply_eq]⟩

end Mul

section Extend

variable {ρ : Type*} [LinearOrder ρ]

/-- Extend a matrix on `{i // i ≠ i₀}` by the identity at `i₀`. -/
def extendAt (i₀ : ρ) (A : Matrix {i // i ≠ i₀} {i // i ≠ i₀} K) : Matrix ρ ρ K :=
  fun i i' => if hi : i = i₀ then (if i' = i₀ then 1 else 0)
    else if hi' : i' = i₀ then 0 else A ⟨i, hi⟩ ⟨i', hi'⟩

theorem lowerUni_extendAt (i₀ : ρ) {A : Matrix {i // i ≠ i₀} {i // i ≠ i₀} K}
    (hA : LowerUni A) : LowerUni (extendAt i₀ A) := by
  intro i j
  constructor
  · intro hij
    unfold extendAt
    split_ifs with h1 h2 h3
    · exact absurd (h2.trans h1.symm) (ne_of_gt hij)
    · rfl
    · rfl
    · exact (hA ⟨i, h1⟩ ⟨j, h3⟩).1 hij
  · rintro rfl
    unfold extendAt
    split_ifs with h1 h2
    · rfl
    · exact (hA ⟨i, h1⟩ ⟨i, h1⟩).2 rfl

theorem upperUni_extendAt (i₀ : ρ) {A : Matrix {i // i ≠ i₀} {i // i ≠ i₀} K}
    (hA : UpperUni A) : UpperUni (extendAt i₀ A) := by
  intro i j
  constructor
  · intro hji
    unfold extendAt
    split_ifs with h1 h2 h3
    · exact absurd (h2.trans h1.symm) (ne_of_lt hji)
    · rfl
    · rfl
    · exact (hA ⟨i, h1⟩ ⟨j, h3⟩).1 hji
  · rintro rfl
    unfold extendAt
    split_ifs with h1 h2
    · rfl
    · exact (hA ⟨i, h1⟩ ⟨i, h1⟩).2 rfl

end Extend

section Main

/-- `M = L S U` with `L` lower unitriangular, `S` partial monomial, `U` upper unitriangular. -/
def HasLSU {ρ γ : Type*} [Fintype ρ] [LinearOrder ρ] [Fintype γ] [LinearOrder γ]
    (M : Matrix ρ γ K) : Prop :=
  ∃ (L : Matrix ρ ρ K) (S : Matrix ρ γ K) (U : Matrix γ γ K),
    LowerUni L ∧ PartialMono S ∧ UpperUni U ∧ M = L * S * U

variable {ρ γ : Type*} [Fintype ρ] [LinearOrder ρ] [Fintype γ] [LinearOrder γ]

/-- Matrices with no columns. -/
theorem hasLSU_of_isEmpty [IsEmpty γ] (M : Matrix ρ γ K) : HasLSU M :=
  ⟨1, M, 1, lowerUni_one, fun _ j => isEmptyElim j, upperUni_one, by simp⟩

/-- **Step A**: the first column `j₀` is zero. -/
theorem hasLSU_of_zero_col (M : Matrix ρ γ K) (j₀ : γ) (hj₀ : ∀ j, j₀ ≤ j)
    (hz : ∀ i, M i j₀ = 0) (hM' : HasLSU (fun i (j : {j // j ≠ j₀}) => M i j.1)) :
    HasLSU M := by
  classical
  obtain ⟨L, S', U', hL, hS', hU', hM⟩ := hM'
  let S : Matrix ρ γ K := Matrix.of fun i j => if h : j = j₀ then 0 else S' i ⟨j, h⟩
  refine ⟨L, S, extendAt j₀ U', hL, ?_, upperUni_extendAt j₀ hU', ?_⟩
  · intro i j i' j' h1 h2
    by_cases hj : j = j₀
    · exact absurd (by simp [S, hj]) h1
    by_cases hj' : j' = j₀
    · exact absurd (by simp [S, hj']) h2
    have h1' : S' i ⟨j, hj⟩ ≠ 0 := by simpa [S, hj] using h1
    have h2' : S' i' ⟨j', hj'⟩ ≠ 0 := by simpa [S, hj'] using h2
    rw [hS' i ⟨j, hj⟩ i' ⟨j', hj'⟩ h1' h2', Subtype.mk.injEq]
  · ext i j
    have hLS : ∀ c (hc : c ≠ j₀), (L * S) i c = (L * S') i ⟨c, hc⟩ := by
      intro c hc
      simp only [Matrix.mul_apply, S, Matrix.of_apply, dif_neg hc]
    have hLS0 : (L * S) i j₀ = 0 := by
      simp [Matrix.mul_apply, S]
    rw [Matrix.mul_apply, Fintype.sum_eq_add_sum_subtype_ne _ j₀, hLS0, zero_mul, zero_add]
    by_cases hj : j = j₀
    · subst hj
      rw [hz]
      symm
      apply Finset.sum_eq_zero
      intro c _
      simp [extendAt, c.2]
    · have := congrFun (congrFun hM i) ⟨j, hj⟩
      simp only at this
      rw [this, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hLS c.1 c.2]
      simp [extendAt, c.2, hj]

theorem extendAt_mul_apply {δ : Type*} (i₀ : ρ) (A : Matrix {i // i ≠ i₀} {i // i ≠ i₀} K)
    (B : Matrix ρ δ K) (i : ρ) (c : δ) :
    (extendAt i₀ A * B) i c = if hi : i = i₀ then B i₀ c else
      ∑ r : {r // r ≠ i₀}, A ⟨i, hi⟩ r * B r.1 c := by
  classical
  rw [Matrix.mul_apply, Fintype.sum_eq_add_sum_subtype_ne _ i₀]
  by_cases hi : i = i₀
  · subst hi
    have h1 : extendAt i A i i = 1 := by simp [extendAt]
    have h2 : ∀ r : {r // r ≠ i}, extendAt i A i r.1 = 0 := fun r => by simp [extendAt, r.2]
    rw [h1, one_mul, Finset.sum_eq_zero (fun r _ => by rw [h2 r, zero_mul]), add_zero, dif_pos rfl]
  · have h1 : extendAt i₀ A i i₀ = 0 := by simp [extendAt, hi]
    have h2 : ∀ r : {r // r ≠ i₀}, extendAt i₀ A i r.1 = A ⟨i, hi⟩ r := fun r => by
      simp [extendAt, hi, r.2]
    rw [h1, zero_mul, zero_add, dif_neg hi]
    exact Finset.sum_congr rfl fun r _ => by rw [h2 r]

theorem mul_extendAt_apply {δ : Type*} (j₀ : γ) (A : Matrix {j // j ≠ j₀} {j // j ≠ j₀} K)
    (B : Matrix δ γ K) (i : δ) (j : γ) :
    (B * extendAt j₀ A) i j = if hj : j = j₀ then B i j₀ else
      ∑ c : {c // c ≠ j₀}, B i c.1 * A c ⟨j, hj⟩ := by
  classical
  rw [Matrix.mul_apply, Fintype.sum_eq_add_sum_subtype_ne _ j₀]
  by_cases hj : j = j₀
  · subst hj
    have h1 : extendAt j A j j = 1 := by simp [extendAt]
    have h2 : ∀ c : {c // c ≠ j}, extendAt j A c.1 j = 0 := fun c => by simp [extendAt, c.2]
    rw [h1, mul_one, Finset.sum_eq_zero (fun c _ => by rw [h2 c, mul_zero]), add_zero, dif_pos rfl]
  · have h1 : extendAt j₀ A j₀ j = 0 := by simp [extendAt, hj]
    have h2 : ∀ c : {c // c ≠ j₀}, extendAt j₀ A c.1 j = A c ⟨j, hj⟩ := fun c => by
      simp [extendAt, hj, c.2]
    rw [h1, mul_zero, zero_add, dif_neg hj]
    exact Finset.sum_congr rfl fun c _ => by rw [h2 c]

/-- **Step B**: pivot at `(i₀, j₀)`, `i₀` the first nonzero row of the first column `j₀`. -/
theorem hasLSU_of_pivot (M : Matrix ρ γ K) (j₀ : γ) (hj₀ : ∀ j, j₀ ≤ j) (i₀ : ρ)
    (hα : M i₀ j₀ ≠ 0) (hmin : ∀ i, i < i₀ → M i j₀ = 0)
    (ih : ∀ N : Matrix {i // i ≠ i₀} {j // j ≠ j₀} K, HasLSU N) : HasLSU M := by
  classical
  set α := M i₀ j₀ with hαdef
  let N : Matrix ρ ρ K := Matrix.of fun i i' => if i' = i₀ ∧ i₀ < i then M i j₀ / α else 0
  let N' : Matrix γ γ K := Matrix.of fun j j' => if j = j₀ ∧ j₀ < j' then M i₀ j' / α else 0
  have hNN : N * N = 0 := by
    ext i i'
    rw [Matrix.mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro r _
    simp only [N, Matrix.of_apply]
    by_cases hr : r = i₀
    · subst hr; simp
    · simp [hr]
  have hN'N' : N' * N' = 0 := by
    ext j j'
    rw [Matrix.mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro c _
    simp only [N', Matrix.of_apply]
    by_cases hc : c = j₀
    · subst hc; simp
    · simp [hc]
  have hlow : LowerUni (1 + N) := by
    intro i j
    constructor
    · intro hij
      simp only [Matrix.add_apply, Matrix.one_apply, N, Matrix.of_apply, if_neg (ne_of_lt hij),
        zero_add]
      rw [if_neg]
      rintro ⟨rfl, h⟩
      exact absurd (lt_trans h hij) (lt_irrefl _)
    · rintro rfl
      simp only [Matrix.add_apply, Matrix.one_apply_eq, N, Matrix.of_apply]
      rw [if_neg (fun h => absurd (h.1 ▸ h.2) (lt_irrefl _)), add_zero]
  have hup : UpperUni (1 + N') := by
    intro i j
    constructor
    · intro hji
      simp only [Matrix.add_apply, Matrix.one_apply, N', Matrix.of_apply, if_neg (ne_of_gt hji),
        zero_add]
      rw [if_neg]
      rintro ⟨rfl, h⟩
      exact absurd (lt_trans h hji) (lt_irrefl _)
    · rintro rfl
      simp only [Matrix.add_apply, Matrix.one_apply_eq, N', Matrix.of_apply]
      rw [if_neg (fun h => absurd (h.1 ▸ h.2) (lt_irrefl _)), add_zero]
  set NM : Matrix ρ γ K := (1 - N) * M with hNMdef
  set M₁ : Matrix ρ γ K := NM * (1 - N') with hM₁def
  -- `(1 - N) M` agrees with `M` in row `i₀` and kills column `j₀` below `i₀`
  have hNM : ∀ i c, NM i c = M i c - (if i₀ < i then M i j₀ / α * M i₀ c else 0) := by
    intro i c
    rw [hNMdef, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply,
      Finset.sum_eq_single i₀]
    · simp only [N, Matrix.of_apply, true_and]
      split_ifs <;> simp
    · intro r _ hr
      simp [N, hr]
    · simp
  have hM₁ : ∀ i j, M₁ i j = NM i j - (if j₀ < j then NM i j₀ * (M i₀ j / α) else 0) := by
    intro i j
    rw [hM₁def, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_apply,
      Finset.sum_eq_single j₀]
    · simp only [N', Matrix.of_apply, true_and]
      split_ifs <;> simp
    · intro c _ hc
      simp [N', hc]
    · simp
  have hcol : ∀ i, M₁ i j₀ = if i = i₀ then α else 0 := by
    intro i
    rw [hM₁, if_neg (lt_irrefl _), sub_zero, hNM]
    rcases lt_trichotomy i i₀ with h | h | h
    · rw [if_neg (not_lt.mpr h.le), sub_zero, if_neg (ne_of_lt h), hmin i h]
    · subst h
      rw [if_neg (lt_irrefl _), sub_zero, if_pos rfl]
    · rw [if_pos h, if_neg (ne_of_gt h)]
      field_simp
      ring
  have hrow : ∀ j, M₁ i₀ j = if j = j₀ then α else 0 := by
    intro j
    rw [hM₁, hNM, hNM]
    simp only [lt_irrefl, if_false, sub_zero]
    by_cases hj : j = j₀
    · subst hj
      simp only [lt_irrefl, if_false, sub_zero, if_true]
      exact hαdef.symm
    · have hlt : j₀ < j := lt_of_le_of_ne (hj₀ j) (Ne.symm hj)
      rw [if_pos hlt, if_neg hj]
      field_simp
      ring
  obtain ⟨L₁, S₁, U₁, hL₁, hS₁, hU₁, hfac₁⟩ := ih (fun i j => M₁ i.1 j.1)
  let S' : Matrix ρ γ K := Matrix.of fun i j => if hi : i = i₀ then (if j = j₀ then α else 0)
    else if hj : j = j₀ then 0 else S₁ ⟨i, hi⟩ ⟨j, hj⟩
  have hfac : M₁ = extendAt i₀ L₁ * S' * extendAt j₀ U₁ := by
    ext i j
    rw [mul_extendAt_apply]
    by_cases hj : j = j₀
    · rw [dif_pos hj, extendAt_mul_apply, hj, hcol]
      by_cases hi : i = i₀
      · rw [dif_pos hi, if_pos hi]
        simp [S']
      · rw [dif_neg hi, if_neg hi]
        symm
        apply Finset.sum_eq_zero
        intro r _
        simp [S', r.2]
    · rw [dif_neg hj]
      by_cases hi : i = i₀
      · subst hi
        rw [hrow, if_neg hj]
        symm
        apply Finset.sum_eq_zero
        intro c _
        rw [extendAt_mul_apply, dif_pos rfl]
        simp [S', c.2]
      · have h1 := congrFun (congrFun hfac₁ ⟨i, hi⟩) ⟨j, hj⟩
        simp only at h1
        rw [h1, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [extendAt_mul_apply, dif_neg hi, Matrix.mul_apply]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        simp [S', r.2, c.2]
  have h1 : (1 + N) * (1 - N) = 1 := by
    have : (1 + N) * (1 - N) = 1 - N * N := by noncomm_ring
    rw [this, hNN, sub_zero]
  have h2 : (1 - N') * (1 + N') = 1 := by
    have : (1 - N') * (1 + N') = 1 - N' * N' := by noncomm_ring
    rw [this, hN'N', sub_zero]
  refine ⟨(1 + N) * extendAt i₀ L₁, S', extendAt j₀ U₁ * (1 + N'),
    hlow.mul (lowerUni_extendAt i₀ hL₁), ?_, (upperUni_extendAt j₀ hU₁).mul hup, ?_⟩
  · intro i j i' j' hne hne'
    have key : ∀ i j, S' i j ≠ 0 → ((i = i₀ ↔ j = j₀) ∧
        ∀ (hi : i ≠ i₀) (hj : j ≠ j₀), S₁ ⟨i, hi⟩ ⟨j, hj⟩ ≠ 0) := by
      intro i j h
      by_cases hi : i = i₀
      · by_cases hj : j = j₀
        · exact ⟨iff_of_true hi hj, fun h' => absurd hi h'⟩
        · exact absurd (by simp [S', hi, hj]) h
      · by_cases hj : j = j₀
        · exact absurd (by simp [S', hi, hj]) h
        · refine ⟨iff_of_false hi hj, fun _ _ => by simpa [S', hi, hj] using h⟩
    obtain ⟨k1, k2⟩ := key i j hne
    obtain ⟨k1', k2'⟩ := key i' j' hne'
    by_cases hi : i = i₀
    · have hj : j = j₀ := k1.mp hi
      subst hi hj
      exact ⟨fun h => (k1'.mp h.symm).symm, fun h => (k1'.mpr h.symm).symm⟩
    · have hj : j ≠ j₀ := fun h => hi (k1.mpr h)
      by_cases hi' : i' = i₀
      · have hj' : j' = j₀ := k1'.mp hi'
        exact ⟨fun h => absurd (h.trans hi') hi, fun h => absurd (h.trans hj') hj⟩
      · have hj' : j' ≠ j₀ := fun h => hi' (k1'.mpr h)
        have := hS₁ ⟨i, hi⟩ ⟨j, hj⟩ ⟨i', hi'⟩ ⟨j', hj'⟩ (k2 hi hj) (k2' hi' hj')
        simpa using this
  · calc M = (1 : Matrix ρ ρ K) * M * (1 : Matrix γ γ K) := by simp
      _ = ((1 + N) * (1 - N)) * M * ((1 - N') * (1 + N')) := by rw [h1, h2]
      _ = (1 + N) * M₁ * (1 + N') := by rw [hM₁def, hNMdef]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hfac]; simp only [Matrix.mul_assoc]

universe u in
theorem exists_LSU_aux (n : ℕ) : ∀ (ρ γ : Type u) [Fintype ρ] [LinearOrder ρ] [Fintype γ]
    [LinearOrder γ], Fintype.card γ = n → ∀ M : Matrix ρ γ K, HasLSU M := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ρ γ _ _ _ _ hn M
  classical
  by_cases hγ : IsEmpty γ
  · exact hasLSU_of_isEmpty M
  · have hne : (Finset.univ : Finset γ).Nonempty :=
      Finset.univ_nonempty_iff.mpr (not_isEmpty_iff.mp hγ)
    set j₀ := Finset.univ.min' hne
    have hj₀ : ∀ j, j₀ ≤ j := fun j => Finset.min'_le _ _ (Finset.mem_univ _)
    have hpos : 0 < Fintype.card γ := Fintype.card_pos_iff.mpr (not_isEmpty_iff.mp hγ)
    have hcard : Fintype.card {j // j ≠ j₀} < n := by
      have := Fintype.card_subtype_compl (fun j => j = j₀)
      rw [Fintype.card_subtype_eq] at this
      rw [this]; omega
    by_cases hz : ∀ i, M i j₀ = 0
    · exact hasLSU_of_zero_col M j₀ hj₀ hz (ih _ hcard ρ {j // j ≠ j₀} rfl _)
    · push Not at hz
      have hne' : (Finset.univ.filter fun i => M i j₀ ≠ 0).Nonempty := by
        obtain ⟨i, hi⟩ := hz
        exact ⟨i, by simp [hi]⟩
      set i₀ := (Finset.univ.filter fun i => M i j₀ ≠ 0).min' hne'
      have hα : M i₀ j₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem _ hne')).2
      have hmin : ∀ i, i < i₀ → M i j₀ = 0 := by
        intro i hi
        by_contra h
        exact absurd (Finset.min'_le _ i (by simp [h])) (not_le.mpr hi)
      exact hasLSU_of_pivot M j₀ hj₀ i₀ hα hmin
        (fun N => ih _ hcard {i // i ≠ i₀} {j // j ≠ j₀} rfl N)

universe u in
/-- **`L S U` decomposition**: every matrix over a field is `L S U`. -/
theorem exists_LSU {ρ γ : Type u} [Fintype ρ] [LinearOrder ρ] [Fintype γ] [LinearOrder γ]
    (M : Matrix ρ γ K) : HasLSU M :=
  exists_LSU_aux _ ρ γ rfl M

end Main

end EpRigidity
