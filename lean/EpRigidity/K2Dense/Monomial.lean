import EpRigidity.Defs.Monomial

/-!
# Monomial matrices, words `P₀ A P₁ A ⋯ A P_r`, and lists of factors

* `monoMat σ d`: the monomial matrix with entry `d i` at `(i, σ i)`; `IsMonomialMat P` says exactly
  that `P = monoMat σ d` with all `d i ≠ 0`.
* Products and inverses of monomial matrices, and `E_aa · n = n · E_{σa,σa}` (with
  `E_aa = diagonal (Pi.single a 1)`).
* `conjMono σ d Y`: the matrix `n⁻¹ Y n` for the monomial `n = monoMat σ⁻¹ (d ∘ σ⁻¹)`, written out.
* `Good A L`: `L = [N₀ A, N₁ A, …, N_{r-1} A, N_r]` with monomial `N_i`. Its product lies in
  `monoWords A r`, and multiplying the factors on the left by invertible diagonal matrices keeps
  this shape.
-/

open Matrix

namespace EpRigidity.K2Dense

variable {𝕜 : Type*} [Field 𝕜] {q : ℕ}

/-- The monomial matrix with entry `d i` at position `(i, σ i)` and zeros elsewhere. -/
def monoMat (σ : Equiv.Perm (Fin q)) (d : Fin q → 𝕜) : Matrix (Fin q) (Fin q) 𝕜 :=
  Matrix.of fun i j => if σ i = j then d i else 0

theorem isMonomialMat_iff (P : Matrix (Fin q) (Fin q) 𝕜) :
    IsMonomialMat P ↔ ∃ σ d, (∀ i, d i ≠ 0) ∧ P = monoMat σ d := Iff.rfl

theorem monoMat_mul_monoMat (σ τ : Equiv.Perm (Fin q)) (d e : Fin q → 𝕜) :
    monoMat σ d * monoMat τ e = monoMat (σ.trans τ) (fun i => d i * e (σ i)) := by
  ext i k
  simp only [monoMat, Matrix.mul_apply, Matrix.of_apply, Equiv.trans_apply]
  rw [Finset.sum_eq_single (σ i)]
  · by_cases h : τ (σ i) = k <;> simp [h]
  · intro j _ hj
    simp [Ne.symm hj]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem monoMat_refl_one : monoMat (Equiv.refl (Fin q)) (fun _ => (1 : 𝕜)) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [monoMat, Matrix.one_apply, h]

theorem monoMat_mul_inv (σ : Equiv.Perm (Fin q)) (d : Fin q → 𝕜) (hd : ∀ i, d i ≠ 0) :
    monoMat σ d * monoMat σ.symm (fun j => (d (σ.symm j))⁻¹) = 1 := by
  rw [monoMat_mul_monoMat, ← monoMat_refl_one]
  congr 1
  · ext i; simp
  · funext i
    simp [hd i]

theorem isUnit_det_monoMat (σ : Equiv.Perm (Fin q)) (d : Fin q → 𝕜) (hd : ∀ i, d i ≠ 0) :
    IsUnit (monoMat σ d).det :=
  Matrix.isUnit_det_of_right_inverse (monoMat_mul_inv σ d hd)

theorem isMonomialMat_det_ne_zero {P : Matrix (Fin q) (Fin q) 𝕜} (hP : IsMonomialMat P) :
    P.det ≠ 0 := by
  obtain ⟨σ, d, hd, rfl⟩ := hP
  exact (isUnit_det_monoMat σ d hd).ne_zero

theorem isMonomialMat_one : IsMonomialMat (1 : Matrix (Fin q) (Fin q) 𝕜) :=
  ⟨Equiv.refl _, fun _ => 1, fun _ => one_ne_zero, monoMat_refl_one.symm⟩

theorem isMonomialMat_mul {P Q : Matrix (Fin q) (Fin q) 𝕜} (hP : IsMonomialMat P)
    (hQ : IsMonomialMat Q) : IsMonomialMat (P * Q) := by
  obtain ⟨σ, d, hd, rfl⟩ := hP
  obtain ⟨τ, e, he, rfl⟩ := hQ
  exact ⟨σ.trans τ, fun i => d i * e (σ i), fun i => mul_ne_zero (hd i) (he _),
    monoMat_mul_monoMat σ τ d e⟩

theorem diagonal_mul_monoMat (t : Fin q → 𝕜) (σ : Equiv.Perm (Fin q)) (d : Fin q → 𝕜) :
    Matrix.diagonal t * monoMat σ d = monoMat σ (fun i => t i * d i) := by
  ext i j
  simp only [Matrix.diagonal_mul, monoMat, Matrix.of_apply]
  split_ifs <;> simp

theorem isMonomialMat_diagonal_mul {P : Matrix (Fin q) (Fin q) 𝕜} (hP : IsMonomialMat P)
    {t : Fin q → 𝕜} (ht : ∀ i, t i ≠ 0) : IsMonomialMat (Matrix.diagonal t * P) := by
  obtain ⟨σ, d, hd, rfl⟩ := hP
  exact ⟨σ, fun i => t i * d i, fun i => mul_ne_zero (ht i) (hd i),
    diagonal_mul_monoMat t σ d⟩

/-- `E_aa · n = n · E_{σ a, σ a}` for `n = monoMat σ d`. -/
theorem single_mul_monoMat (a : Fin q) (σ : Equiv.Perm (Fin q)) (d : Fin q → 𝕜) :
    Matrix.diagonal (Pi.single a 1) * monoMat σ d =
      monoMat σ d * Matrix.diagonal (Pi.single (σ a) 1) := by
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, monoMat, Matrix.of_apply]
  by_cases hij : σ i = j
  · subst hij
    by_cases hia : i = a
    · subst hia; simp
    · have : σ i ≠ σ a := fun h => hia (σ.injective h)
      simp [Pi.single_eq_of_ne hia, Pi.single_eq_of_ne this]
  · simp [hij]

/-- The matrix `n⁻¹ Y n` for `n = monoMat σ⁻¹ (d ∘ σ⁻¹)`, written out. -/
def conjMono (σ : Equiv.Perm (Fin q)) (d : Fin q → 𝕜) (Y : Matrix (Fin q) (Fin q) 𝕜) :
    Matrix (Fin q) (Fin q) 𝕜 :=
  Matrix.of fun a b => (d a)⁻¹ * Y (σ a) (σ b) * d b

theorem monoMat_mul_conjMono (σ : Equiv.Perm (Fin q)) (d : Fin q → 𝕜) (hd : ∀ i, d i ≠ 0)
    (Y : Matrix (Fin q) (Fin q) 𝕜) :
    monoMat σ.symm (fun i => d (σ.symm i)) * conjMono σ d Y =
      Y * monoMat σ.symm (fun i => d (σ.symm i)) := by
  ext a b
  simp only [Matrix.mul_apply, monoMat, conjMono, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ.symm a), Finset.sum_eq_single (σ b)]
  · simp only [ite_true, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    field_simp [hd (σ.symm a)]
  · intro j _ hj
    have : σ.symm j ≠ b := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro j _ hj
    simp [Ne.symm hj]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Words and lists of factors -/

theorem mul_mem_monoWords (A : Matrix (Fin q) (Fin q) 𝕜) {P : Matrix (Fin q) (Fin q) 𝕜}
    (hP : IsMonomialMat P) : ∀ (r : ℕ) {Y : Matrix (Fin q) (Fin q) 𝕜}, Y ∈ monoWords A r →
      P * A * Y ∈ monoWords A (r + 1) := by
  intro r
  induction r with
  | zero =>
    intro Y hY
    exact ⟨P, hP, Y, hY, rfl⟩
  | succ r ih =>
    intro Y hY
    obtain ⟨Y', hY', P', hP', rfl⟩ := hY
    exact ⟨P * A * Y', ih hY', P', hP', by simp only [mul_assoc]⟩

/-- `L = [N₀ A, N₁ A, …, N_{r-1} A, N_r]` with monomial `N_i`. -/
inductive Good (A : Matrix (Fin q) (Fin q) 𝕜) : List (Matrix (Fin q) (Fin q) 𝕜) → Prop
  | single (N : Matrix (Fin q) (Fin q) 𝕜) : IsMonomialMat N → Good A [N]
  | cons (N : Matrix (Fin q) (Fin q) 𝕜) (L : List (Matrix (Fin q) (Fin q) 𝕜)) :
      IsMonomialMat N → Good A L → Good A (N * A :: L)

variable {A : Matrix (Fin q) (Fin q) 𝕜}

theorem Good.ne_nil {L : List (Matrix (Fin q) (Fin q) 𝕜)} (h : Good A L) : L ≠ [] := by
  cases h <;> simp

theorem Good.prod_mem {L : List (Matrix (Fin q) (Fin q) 𝕜)} (h : Good A L) :
    L.prod ∈ monoWords A (L.length - 1) := by
  induction h with
  | single N hN =>
    simp only [List.prod_cons, List.prod_nil, mul_one, List.length_cons, List.length_nil]
    exact hN
  | cons N L hN hL ih =>
    have hlen : L.length - 1 + 1 = L.length := by
      have := List.length_pos_of_ne_nil hL.ne_nil
      omega
    rw [List.prod_cons, List.length_cons, Nat.add_sub_cancel, ← hlen]
    exact mul_mem_monoWords A hN _ ih

theorem Good.det_prod_ne_zero (hA : A.det ≠ 0) {L : List (Matrix (Fin q) (Fin q) 𝕜)}
    (h : Good A L) : L.prod.det ≠ 0 := by
  induction h with
  | single N hN => simpa using isMonomialMat_det_ne_zero hN
  | cons N L hN hL ih =>
    rw [List.prod_cons, Matrix.det_mul, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero (isMonomialMat_det_ne_zero hN) hA) ih

/-- Multiplying the first factor on the left by a monomial matrix keeps the shape. -/
theorem Good.monoMul {M : Matrix (Fin q) (Fin q) 𝕜} {L : List (Matrix (Fin q) (Fin q) 𝕜)}
    (h : Good A (M :: L)) {n : Matrix (Fin q) (Fin q) 𝕜} (hn : IsMonomialMat n) :
    Good A (n * M :: L) := by
  cases h with
  | single N hN => exact Good.single _ (isMonomialMat_mul hn hN)
  | cons N L' hN hL =>
    rw [← mul_assoc]
    exact Good.cons _ _ (isMonomialMat_mul hn hN) hL

/-- Prepending `A` (that is, `1 · A`) keeps the shape. -/
theorem Good.consA {L : List (Matrix (Fin q) (Fin q) 𝕜)} (h : Good A L) : Good A (A :: L) := by
  have := Good.cons (A := A) 1 L isMonomialMat_one h
  rwa [one_mul] at this

/-- Multiplying every factor on the left by an invertible diagonal matrix keeps the shape. -/
theorem Good.diagMul {L : List (Matrix (Fin q) (Fin q) 𝕜)} (h : Good A L) :
    ∀ (D : Fin L.length → Fin q → 𝕜), (∀ k a, D k a ≠ 0) →
      Good A (List.ofFn fun k : Fin L.length => Matrix.diagonal (D k) * L[k.1]) := by
  induction h with
  | single N hN =>
    intro D hD
    simp only [List.length_cons, List.length_nil, List.ofFn_succ, List.ofFn_zero]
    exact Good.single _ (isMonomialMat_diagonal_mul hN (hD 0))
  | cons N L hN hL ih =>
    intro D hD
    rw [List.ofFn_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    rw [← mul_assoc]
    exact Good.cons _ _ (isMonomialMat_diagonal_mul hN (hD 0))
      (ih (fun k => D k.succ) (fun k a => hD _ a))

end EpRigidity.K2Dense
