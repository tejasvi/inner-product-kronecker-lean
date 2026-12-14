import EpRigidity.HypothesesV3
import EpRigidity.Proofs.V3.BaseChange

/-!
# [82, Lemma 3.3] (time expansion), proved: `BB_F_L33_holds`

`BB_F_L33` (module `EpRigidity.HypothesesV3`) is Lemma 3.3 of the preprint *The logarithmic
exponent of finite Fourier transforms* ([82] in Paper I): for the transfer `M ∈ C_s(h)` of a
binary linear system and `d ≥ 1`, `I_d ⊗ M` lies in the Zariski closure of the sums of a matrix of
rank at most `s` and a matrix with at most `d 2^{d-1}` nonzero entries in every row.

The proof follows [82]. Write the states as `v = C v + A x` and the readout as
`y = Q x + P v`, so that `M = Q + P (1 - C)⁻¹ A`. Repeat every input and state on `d` time values
and apply a `d × d` time map `T` after each state: the transfer becomes `Y = (1 ⊗ P) F + 1 ⊗ Q`
where `(1 - T ⊗ C) F = T ⊗ A`.

* For `T = R_t = 1 + t N` (`N` the shift `e_j ↦ e_{j+1}`), `F` is an explicit polynomial in `t`
  (`fsol`), and at `t = 0` the transfer is `I_d ⊗ M`.
* For `t ≠ 0`, `R_t` has the cyclic vector `e_0`, so a rank-one change `T'` of `R_t` is nilpotent:
  `T' = W N W⁻¹` with `W` the Krylov matrix of `e_0` (`krylov_shift`).
* For nilpotent `T'` the solution is a finite sum, and every row of its transfer is supported on
  the inputs reachable from one state through at most `d - 2` further states, at most `2^{d-1}`
  of them, times `d` time values (`row_support_nil`).
* The two transfers differ by a matrix of rank at most `s`: `(1 - T ⊗ C)(F - F')` factors through
  `(T - T') ⊗ 1` (`rank_sub_le`).
* A polynomial family that lies in a set for `t ≠ 0` has its value at `0` in the Zariski closure
  of the set, over an infinite field (`mem_matZariskiClosure_of_polyFam`).

The lemma is proved over every infinite field (`time_expansion`); `BB_F_L33_holds` is its case for
algebraically closed fields. The development uses Mathlib and the definitions of the package only.
-/

open Matrix
open scoped Kronecker

namespace EpRigidity
namespace F82

/-! ## Polynomial families of matrices -/

section PolyFam

variable {k : Type*} [Field k]

/-- A family of matrices whose entries are polynomial functions of the parameter. -/
def PolyFam {m n : Type*} (f : k → Matrix m n k) : Prop :=
  ∃ q : Matrix m n (Polynomial k), ∀ t, f t = q.map (Polynomial.evalRingHom t)

variable {m n o : Type*}

theorem PolyFam.const (X : Matrix m n k) : PolyFam (fun _ : k => X) :=
  ⟨X.map Polynomial.C, fun t => by ext i j; simp⟩

theorem PolyFam.pow_smul (e : ℕ) (X : Matrix m n k) : PolyFam (fun t : k => t ^ e • X) :=
  ⟨(Polynomial.X ^ e : Polynomial k) • X.map Polynomial.C, fun t => by ext i j; simp <;> ring⟩

theorem PolyFam.smul_id (X : Matrix m n k) : PolyFam (fun t : k => t • X) := by
  simpa using PolyFam.pow_smul 1 X

theorem PolyFam.add {f g : k → Matrix m n k} (hf : PolyFam f) (hg : PolyFam g) :
    PolyFam (fun t => f t + g t) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun t => by show f t + g t = _; rw [hp, hq]; ext i j; simp⟩

theorem PolyFam.mul [Fintype n] {f : k → Matrix m n k} {g : k → Matrix n o k} (hf : PolyFam f)
    (hg : PolyFam g) : PolyFam (fun t => f t * g t) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun t => by show f t * g t = _; rw [hp, hq, Matrix.map_mul]⟩

theorem PolyFam.sum {β : Type*} (s : Finset β) {f : β → k → Matrix m n k}
    (hf : ∀ b ∈ s, PolyFam (f b)) : PolyFam (fun t => ∑ b ∈ s, f b t) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using PolyFam.const (0 : Matrix m n k)
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    simpa only [Finset.sum_insert ha] using h1.add h2

/-- **The closure of a polynomial family.** Over an infinite field, if a polynomial family of
matrices lies in `S` at every nonzero parameter, its value at `0` lies in the Zariski closure of
`S`. -/
theorem mem_matZariskiClosure_of_polyFam [Infinite k] {S : Set (Matrix m n k)}
    {f : k → Matrix m n k} (hf : PolyFam f) (hS : ∀ t : k, t ≠ 0 → f t ∈ S) :
    f 0 ∈ matZariskiClosure S := by
  obtain ⟨q, hq⟩ := hf
  intro p hp
  let P : Polynomial k := MvPolynomial.eval₂ Polynomial.C (fun ij => q ij.1 ij.2) p
  have hc (t : k) : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id k := by
    ext a
    simp
  have key (t : k) :
      Polynomial.eval t P = MvPolynomial.eval (fun ij => f t ij.1 ij.2) p := by
    have h := MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom t) Polynomial.C
      (fun ij => q ij.1 ij.2) p
    rw [hc t] at h
    rw [hq t]
    exact h
  have hP : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hinf : ({0}ᶜ : Set k).Infinite := (Set.finite_singleton (0 : k)).infinite_compl
    refine hinf.mono fun t ht => ?_
    have ht' : t ≠ 0 := ht
    change Polynomial.eval t P = 0
    rw [key t]
    exact hp _ (hS t ht')
  have h0 := key 0
  rw [hP, Polynomial.eval_zero] at h0
  exact h0.symm

end PolyFam

/-! ## The time shift and the Krylov basis of `1 + t N` -/

section Shift

variable {k : Type*} [Field k]

/-- The shift on `d` time values, `e_j ↦ e_{j+1}` (and `e_{d-1} ↦ 0`). -/
def tShift (d : ℕ) : Matrix (Fin d) (Fin d) k := fun i j => if i.val = j.val + 1 then 1 else 0

theorem tShift_pow_apply (d e : ℕ) (i j : Fin d) :
    (tShift (k := k) d ^ e) i j = if i.val = j.val + e then 1 else 0 := by
  induction e generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases h : i = j
    · simp [h]
    · have h' : i.val ≠ j.val := fun hv => h (Fin.ext hv)
      simp [h, h']
  | succ e ih =>
    rw [pow_succ, Matrix.mul_apply]
    by_cases hj : j.val + 1 < d
    · rw [Finset.sum_eq_single ⟨j.val + 1, hj⟩]
      · rw [ih]
        simp only [tShift]
        split_ifs <;> simp_all <;> omega
      · intro b _ hb
        have : b.val ≠ j.val + 1 := fun h => hb (Fin.ext h)
        simp [tShift, this]
      · simp
    · rw [Finset.sum_eq_zero]
      · have : i.val ≠ j.val + (e + 1) := by omega
        simp [this]
      · intro b _
        have : b.val ≠ j.val + 1 := by omega
        simp [tShift, this]

theorem tShift_pow_self (d : ℕ) : (tShift (k := k) d) ^ d = 0 := by
  ext i j
  rw [tShift_pow_apply]
  have : i.val ≠ j.val + d := by omega
  simp [this]

variable {d : ℕ}

/-- The Krylov vectors `(1 + t N)^j e_0`. -/
def kv (hd : 0 < d) (t : k) (j : ℕ) : Fin d → k :=
  ((1 + t • tShift d) ^ j) *ᵥ Pi.single (⟨0, hd⟩ : Fin d) 1

theorem kv_succ (hd : 0 < d) (t : k) (j : ℕ) (i : Fin d) :
    kv hd t (j + 1) i = kv hd t j i + t * ∑ l : Fin d, tShift d i l * kv hd t j l := by
  simp only [kv]
  rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply,
    Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec]
  rfl

/-- The Krylov vectors are triangular: `kv j` vanishes below position `j` and equals `t^j` there. -/
theorem kv_tri (hd : 0 < d) (t : k) (j : ℕ) :
    (∀ i : Fin d, j < i.val → kv hd t j i = 0) ∧ (∀ i : Fin d, i.val = j → kv hd t j i = t ^ j) := by
  induction j with
  | zero =>
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · simp only [kv, pow_zero, Matrix.one_mulVec]
      have : i ≠ ⟨0, hd⟩ := fun h => by rw [h] at hi; simp at hi
      simp [Pi.single_apply, this]
    · simp only [kv, pow_zero, Matrix.one_mulVec]
      have : i = ⟨0, hd⟩ := Fin.ext hi
      simp [this]
  | succ j ih =>
    obtain ⟨hA, hB⟩ := ih
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [kv_succ, hA i (by omega)]
      rw [Finset.sum_eq_zero]
      · simp
      · intro l _
        by_cases h : i.val = l.val + 1
        · rw [hA l (by omega)]; simp
        · simp [tShift, h]
    · rw [kv_succ, hA i (by omega)]
      rw [Finset.sum_eq_single ⟨j, by omega⟩]
      · rw [hB ⟨j, by omega⟩ rfl]
        have : i.val = j + 1 := hi
        simp [tShift, this, pow_succ, mul_comm]
      · intro b _ hb
        have : i.val ≠ b.val + 1 := fun h => hb (Fin.ext (by simp only; omega))
        simp [tShift, this]
      · simp

/-- The Krylov matrix, with columns `kv 0, …, kv (d-1)`. -/
def krylov (hd : 0 < d) (t : k) : Matrix (Fin d) (Fin d) k := fun i j => kv hd t j.val i

theorem krylov_isUnit_det (hd : 0 < d) {t : k} (ht : t ≠ 0) : IsUnit (krylov hd t).det := by
  have hup : (krylov hd t).IsUpperTriangular := by
    intro i j hij
    exact (kv_tri hd t j.val).1 i hij
  rw [Matrix.det_of_isUpperTriangular hup]
  refine isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
  simp only [krylov]
  rw [(kv_tri hd t i.val).2 i rfl]
  exact pow_ne_zero _ ht

/-- The column `(1 + t N)^d e_0`, as a `d × 1` matrix. -/
def kcol (hd : 0 < d) (t : k) : Matrix (Fin d) Unit k := fun i _ => kv hd t d i

/-- The row `e_{d-1}ᵀ`, as a `1 × d` matrix. -/
def lastRow (d : ℕ) : Matrix Unit (Fin d) k := fun _ j => if j.val + 1 = d then 1 else 0

/-- `(1 + t N) W = W N + u e_{d-1}ᵀ` for the Krylov matrix `W`, with `u = (1 + t N)^d e_0`. -/
theorem krylov_shift (hd : 0 < d) (t : k) :
    (1 + t • tShift d) * krylov hd t = krylov hd t * tShift d + kcol hd t * lastRow (k := k) d := by
  ext i j
  have hcol : ((1 + t • tShift d) * krylov hd t : Matrix (Fin d) (Fin d) k) i j =
      kv hd t (j.val + 1) i := by
    simp only [kv]
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    rfl
  rw [hcol, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Finset.univ_unique, Finset.sum_singleton, krylov, tShift, kcol, lastRow, mul_ite,
    mul_one, mul_zero]
  by_cases hj : j.val + 1 < d
  · rw [Finset.sum_eq_single ⟨j.val + 1, hj⟩]
    · have : j.val + 1 ≠ d := by omega
      simp [this]
    · intro b _ hb
      have : b.val ≠ j.val + 1 := fun h => hb (Fin.ext h)
      simp [this]
    · simp
  · have hjd : j.val + 1 = d := by omega
    rw [Finset.sum_eq_zero]
    · simp [hjd]
    · intro b _
      have : b.val ≠ j.val + 1 := by omega
      simp [this]

/-- **A nilpotent rank-one change of `1 + t N`.** For `t ≠ 0` there are `X`, `Y` (a column and a
row) such that `(1 + t N) - X Y` is nilpotent of index at most `d`. -/
theorem exists_nilpotent_rankOne (hd : 0 < d) {t : k} (ht : t ≠ 0) :
    ∃ (X : Matrix (Fin d) Unit k) (Y : Matrix Unit (Fin d) k),
      ((1 + t • tShift d) - X * Y) ^ d = 0 := by
  have hW := krylov_isUnit_det hd ht
  have h1 : (1 + t • tShift d) - kcol hd t * (lastRow (k := k) d * (krylov hd t)⁻¹) =
      krylov hd t * tShift d * (krylov hd t)⁻¹ := by
    have h3 : (1 : Matrix (Fin d) (Fin d) k) + t • tShift d =
        ((1 + t • tShift d) * krylov hd t) * (krylov hd t)⁻¹ := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hW, Matrix.mul_one]
    rw [h3, krylov_shift hd t, Matrix.add_mul, Matrix.mul_assoc (kcol hd t)]
    exact add_sub_cancel_right _ _
  refine ⟨kcol hd t, lastRow (k := k) d * (krylov hd t)⁻¹, ?_⟩
  rw [h1]
  have hpow : ∀ e : ℕ, (krylov hd t * tShift d * (krylov hd t)⁻¹) ^ e =
      krylov hd t * (tShift d) ^ e * (krylov hd t)⁻¹ := by
    intro e
    induction e with
    | zero => simp [Matrix.mul_nonsing_inv _ hW]
    | succ e ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (krylov hd t)⁻¹ (krylov hd t), Matrix.nonsing_inv_mul _ hW,
        Matrix.one_mul]
  rw [hpow, tShift_pow_self]
  simp

end Shift

/-! ## Readout matrices of a system -/

section Readout

variable {k : Type*} [Field k] {ι o : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ}

/-- The direct-input readout coefficients of a system. -/
def directR (S : LinSystem k ι o s) : Matrix o ι k :=
  fun r i => match S.out r with
    | some (c, Sum.inl i') => if i' = i then c else 0
    | _ => 0

/-- The state readout coefficients of a system. -/
def stateR (S : LinSystem k ι o s) : Matrix o (Fin s) k :=
  fun r j => match S.out r with
    | some (c, Sum.inr j') => if j' = j then c else 0
    | _ => 0

theorem transfer_eq' (S : LinSystem k ι o s) :
    S.transfer = directR S + stateR S * ((1 - S.C)⁻¹ * S.A) := by
  ext r i
  simp only [LinSystem.transfer, directR, stateR, Matrix.add_apply, Matrix.mul_apply]
  rcases S.out r with _ | ⟨c, src | j⟩
  · simp
  · simp
  · simp [ite_mul]

end Readout

/-! ## Reachable inputs -/

section Reach

variable {k : Type*} [Field k] {ι o : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ}

/-- The inputs contributed by a source, given the sets `T j` contributed by the states. -/
def srcSet (T : Fin s → Finset ι) : ι ⊕ Fin s → Finset ι
  | Sum.inl i => {i}
  | Sum.inr j => T j

/-- `reach S m j`: the inputs reachable from state `j` through at most `m` further states. -/
def reach (S : LinSystem k ι o s) : ℕ → Fin s → Finset ι
  | 0, j => srcSet (fun _ => ∅) (S.src₁ j) ∪ srcSet (fun _ => ∅) (S.src₂ j)
  | m + 1, j => srcSet (reach S m) (S.src₁ j) ∪ srcSet (reach S m) (S.src₂ j)

theorem card_srcSet_le {T : Fin s → Finset ι} {B : ℕ} (hB : 1 ≤ B) (hT : ∀ j, (T j).card ≤ B)
    (x : ι ⊕ Fin s) : (srcSet T x).card ≤ B := by
  cases x with
  | inl i => simpa [srcSet] using hB
  | inr j => exact hT j

theorem card_reach_le (S : LinSystem k ι o s) (m : ℕ) (j : Fin s) :
    (reach S m j).card ≤ 2 ^ (m + 1) := by
  induction m generalizing j with
  | zero =>
    have h := fun x => card_srcSet_le (T := fun _ : Fin s => (∅ : Finset ι)) (B := 1) le_rfl
      (fun _ => by simp) x
    calc (reach S 0 j).card ≤ _ + _ := Finset.card_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add (h _) (h _)
      _ = 2 ^ (0 + 1) := by norm_num
  | succ m ih =>
    have h := fun x => card_srcSet_le (T := reach S m) (B := 2 ^ (m + 1))
      (Nat.one_le_two_pow) ih x
    calc (reach S (m + 1) j).card ≤ _ + _ := Finset.card_union_le _ _
      _ ≤ 2 ^ (m + 1) + 2 ^ (m + 1) := Nat.add_le_add (h _) (h _)
      _ = 2 ^ (m + 1 + 1) := by ring

theorem reach_mono_succ (S : LinSystem k ι o s) (m : ℕ) (j : Fin s) :
    reach S m j ⊆ reach S (m + 1) j := by
  induction m generalizing j with
  | zero =>
    simp only [reach]
    apply Finset.union_subset_union <;>
    · rcases (show ∀ x : ι ⊕ Fin s, srcSet (fun _ => ∅) x ⊆ srcSet (reach S 0) x from by
          intro x; cases x <;> simp [srcSet]) with h
      exact h _
  | succ m ih =>
    simp only [reach]
    apply Finset.union_subset_union <;>
    · rcases (show ∀ x : ι ⊕ Fin s, srcSet (reach S m) x ⊆ srcSet (reach S (m + 1)) x from by
          intro x; cases x with
          | inl i => exact subset_rfl
          | inr j' => exact ih j') with h
      exact h _

theorem reach_mono (S : LinSystem k ι o s) {m m' : ℕ} (h : m ≤ m') (j : Fin s) :
    reach S m j ⊆ reach S m' j := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans (reach_mono_succ S _ j)

theorem src_of_C_ne_zero (S : LinSystem k ι o s) {j j' : Fin s} (h : S.C j j' ≠ 0) :
    S.src₁ j = Sum.inr j' ∨ S.src₂ j = Sum.inr j' := by
  by_contra hc
  rw [not_or] at hc
  apply h
  simp [LinSystem.C, hc.1, hc.2]

theorem src_of_A_ne_zero (S : LinSystem k ι o s) {j : Fin s} {i : ι} (h : S.A j i ≠ 0) :
    S.src₁ j = Sum.inl i ∨ S.src₂ j = Sum.inl i := by
  by_contra hc
  rw [not_or] at hc
  apply h
  simp [LinSystem.A, hc.1, hc.2]

theorem mem_reach_of_ne_zero (S : LinSystem k ι o s) (n : ℕ) (j : Fin s) (i : ι)
    (h : (S.C ^ n * S.A) j i ≠ 0) : i ∈ reach S n j := by
  induction n generalizing j with
  | zero =>
    rw [pow_zero, Matrix.one_mul] at h
    simp only [reach]
    rcases src_of_A_ne_zero S h with h1 | h1
    · exact Finset.mem_union_left _ (by rw [h1]; simp [srcSet])
    · exact Finset.mem_union_right _ (by rw [h1]; simp [srcSet])
  | succ n ih =>
    rw [pow_succ', Matrix.mul_assoc, Matrix.mul_apply] at h
    obtain ⟨j', _, hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hC : S.C j j' ≠ 0 := left_ne_zero_of_mul hj'
    have hR : (S.C ^ n * S.A) j' i ≠ 0 := right_ne_zero_of_mul hj'
    have hi := ih j' hR
    simp only [reach]
    rcases src_of_C_ne_zero S hC with h1 | h1
    · exact Finset.mem_union_left _ (by rw [h1]; exact hi)
    · exact Finset.mem_union_right _ (by rw [h1]; exact hi)

end Reach

/-! ## Kronecker products -/

section Kron

variable {k : Type*} [Field k] {l m n p l' m' n' : Type*}

theorem kron_mul_kron [Fintype m] [Fintype m'] (A : Matrix l m k) (B : Matrix m n k)
    (A' : Matrix l' m' k) (B' : Matrix m' n' k) :
    (A ⊗ₖ A') * (B ⊗ₖ B') = (A * B) ⊗ₖ (A' * B') :=
  (Matrix.mul_kronecker_mul A B A' B').symm

theorem kron_sub_left (A B : Matrix l m k) (C : Matrix n p k) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext ⟨i, i'⟩ ⟨j, j'⟩
  simp [sub_mul]

theorem kron_sub_right (A : Matrix l m k) (B C : Matrix n p k) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext ⟨i, i'⟩ ⟨j, j'⟩
  simp [mul_sub]

theorem kron_pow [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m k) (B : Matrix n n k) (e : ℕ) : (A ⊗ₖ B) ^ e = (A ^ e) ⊗ₖ (B ^ e) := by
  induction e with
  | zero => simp [Matrix.one_kronecker_one]
  | succ e ih => rw [pow_succ, ih, kron_mul_kron, ← pow_succ, ← pow_succ]

end Kron

/-! ## Time-expanded transfers -/

section Expansion

variable {k : Type*} [Field k] {ι o : Type*} [Fintype ι] [DecidableEq ι] {s d : ℕ}

/-- The time-expanded readout `(1 ⊗ P) F + 1 ⊗ Q`. -/
def tRead (S : LinSystem k ι o s) (d : ℕ) (F : Matrix (Fin d × Fin s) (Fin d × ι) k) :
    Matrix (Fin d × o) (Fin d × ι) k :=
  ((1 : Matrix (Fin d) (Fin d) k) ⊗ₖ stateR S) * F + (1 : Matrix (Fin d) (Fin d) k) ⊗ₖ directR S

/-- **Rank of the difference of two time-expanded transfers.** If `F` and `F'` solve the expanded
state equations for the time maps `T` and `T'`, `1 - T ⊗ C` is invertible and `T - T' = X Y` with
`X` a single column, then `F - F'` has rank at most `s`. -/
theorem rank_sub_le (S : LinSystem k ι o s) {T T' : Matrix (Fin d) (Fin d) k}
    {F F' : Matrix (Fin d × Fin s) (Fin d × ι) k}
    (hF : (1 - T ⊗ₖ S.C) * F = T ⊗ₖ S.A) (hF' : (1 - T' ⊗ₖ S.C) * F' = T' ⊗ₖ S.A)
    (hU : IsUnit (1 - T ⊗ₖ S.C).det) {X : Matrix (Fin d) Unit k} {Y : Matrix Unit (Fin d) k}
    (hXY : T - T' = X * Y) : (F - F').rank ≤ s := by
  have hB : 1 - T ⊗ₖ S.C = (1 - T' ⊗ₖ S.C) - (T - T') ⊗ₖ S.C := by
    rw [kron_sub_left]; abel
  have e1 : (1 - T ⊗ₖ S.C) * F' = T' ⊗ₖ S.A - ((T - T') ⊗ₖ S.C) * F' := by
    rw [hB, Matrix.sub_mul, hF']
  have e2 : (X ⊗ₖ (1 : Matrix (Fin s) (Fin s) k)) *
      ((Y ⊗ₖ (1 : Matrix (Fin s) (Fin s) k)) *
        ((1 : Matrix (Fin d) (Fin d) k) ⊗ₖ S.A +
          ((1 : Matrix (Fin d) (Fin d) k) ⊗ₖ S.C) * F')) =
      (T - T') ⊗ₖ S.A + ((T - T') ⊗ₖ S.C) * F' := by
    rw [← Matrix.mul_assoc, kron_mul_kron, ← hXY, Matrix.mul_add, kron_mul_kron,
      ← Matrix.mul_assoc, kron_mul_kron]
    simp only [Matrix.mul_one, Matrix.one_mul]
  have key : (1 - T ⊗ₖ S.C) * (F - F') =
      (X ⊗ₖ (1 : Matrix (Fin s) (Fin s) k)) *
        ((Y ⊗ₖ (1 : Matrix (Fin s) (Fin s) k)) *
          ((1 : Matrix (Fin d) (Fin d) k) ⊗ₖ S.A +
            ((1 : Matrix (Fin d) (Fin d) k) ⊗ₖ S.C) * F')) := by
    rw [e2, Matrix.mul_sub, hF, e1]
    simp only [kron_sub_left, Matrix.sub_mul]
    abel
  have hFF : F - F' = (1 - T ⊗ₖ S.C)⁻¹ * ((1 - T ⊗ₖ S.C) * (F - F')) := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU, Matrix.one_mul]
  have hr1 : (X ⊗ₖ (1 : Matrix (Fin s) (Fin s) k)).rank ≤ s := by
    have h := Matrix.rank_le_card_width (X ⊗ₖ (1 : Matrix (Fin s) (Fin s) k))
    simpa using h
  rw [hFF, key]
  exact (Matrix.rank_mul_le_right _ _).trans ((Matrix.rank_mul_le_left _ _).trans hr1)

/-- The solution of the expanded equations for a nilpotent time map. -/
def fnil (S : LinSystem k ι o s) (T' : Matrix (Fin d) (Fin d) k) :
    Matrix (Fin d × Fin s) (Fin d × ι) k :=
  ∑ n ∈ Finset.range d, (T' ^ (n + 1)) ⊗ₖ (S.C ^ n * S.A)

theorem fnil_spec (S : LinSystem k ι o s) {T' : Matrix (Fin d) (Fin d) k} (hT : T' ^ d = 0) :
    (1 - T' ⊗ₖ S.C) * fnil S T' = T' ⊗ₖ S.A := by
  have hstep : ∀ n : ℕ, (T' ⊗ₖ S.C) * ((T' ^ (n + 1)) ⊗ₖ (S.C ^ n * S.A)) =
      (T' ^ (n + 1 + 1)) ⊗ₖ (S.C ^ (n + 1) * S.A) := by
    intro n
    rw [kron_mul_kron, ← pow_succ', ← Matrix.mul_assoc, ← pow_succ']
  have h1 : (1 - T' ⊗ₖ S.C) * fnil S T' = ∑ n ∈ Finset.range d,
      ((T' ^ (n + 1)) ⊗ₖ (S.C ^ n * S.A) - (T' ^ (n + 1 + 1)) ⊗ₖ (S.C ^ (n + 1) * S.A)) := by
    rw [fnil, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sum, Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun n _ => hstep n
  have htel := Finset.sum_range_sub'
    (fun n : ℕ => (T' ^ (n + 1)) ⊗ₖ (S.C ^ n * S.A)) d
  have hfd : (T' ^ (d + 1)) ⊗ₖ (S.C ^ d * S.A) = 0 := by
    rw [pow_succ, hT, Matrix.zero_mul, Matrix.zero_kronecker]
  rw [h1, htel, hfd, sub_zero]
  simp

theorem tRead_fnil_apply (S : LinSystem k ι o s) (T' : Matrix (Fin d) (Fin d) k) (i : Fin d)
    (q : o) (i' : Fin d) (j : ι) :
    tRead S d (fnil S T') (i, q) (i', j) =
      (∑ n ∈ Finset.range d, (T' ^ (n + 1)) i i' * (stateR S * (S.C ^ n * S.A)) q j) +
        (1 : Matrix (Fin d) (Fin d) k) i i' * directR S q j := by
  simp only [tRead, fnil, Matrix.mul_sum, kron_mul_kron, Matrix.one_mul, Matrix.add_apply,
    Matrix.sum_apply, Matrix.kroneckerMap_apply]

theorem nnzV_le_card_of_zero {α : Type*} [Fintype α] (w : α → k) (J : Finset α)
    (h : ∀ a ∉ J, w a = 0) : nnzV w ≤ J.card := by
  classical
  unfold nnzV
  apply Finset.card_le_card
  intro a ha
  rw [Finset.mem_filter] at ha
  by_contra haJ
  exact ha.2 (h a haJ)

/-- **Row support of a nilpotent time expansion.** Every row of the transfer of the expanded
system with a nilpotent time map has at most `d 2^{d-1}` nonzero entries. -/
theorem row_support_nil (S : LinSystem k ι o s) {T' : Matrix (Fin d) (Fin d) k}
    (hT : T' ^ d = 0) (hd : 1 ≤ d) (r : Fin d × o) :
    nnzV (tRead S d (fnil S T') r) ≤ d * 2 ^ (d - 1) := by
  classical
  obtain ⟨i, q⟩ := r
  have hpow : ∀ n ∈ Finset.range d, d - 1 ≤ n → T' ^ (n + 1) = 0 := by
    intro n hn hn'
    have : n + 1 = d := by rw [Finset.mem_range] at hn; omega
    rw [this, hT]
  have hsupp : ∃ J : Finset ι, J.card ≤ 2 ^ (d - 1) ∧
      ∀ (i' : Fin d) (j : ι), j ∉ J → tRead S d (fnil S T') (i, q) (i', j) = 0 := by
    rcases hq : S.out q with _ | ⟨c, src | j₀⟩
    · refine ⟨∅, by simp, fun i' j _ => ?_⟩
      rw [tRead_fnil_apply]
      have h1 : ∀ x : Matrix (Fin s) ι k, (stateR S * x) q j = 0 := by
        intro x; simp [Matrix.mul_apply, stateR, hq]
      simp [h1, directR, hq]
    · refine ⟨{src}, by simp [Nat.one_le_two_pow], fun i' j hj => ?_⟩
      rw [tRead_fnil_apply]
      have h1 : ∀ x : Matrix (Fin s) ι k, (stateR S * x) q j = 0 := by
        intro x; simp [Matrix.mul_apply, stateR, hq]
      have hj' : src ≠ j := fun h => hj (by simp [h])
      simp [h1, directR, hq, hj']
    · have hsum : ∀ (n : ℕ) (j : ι), (stateR S * (S.C ^ n * S.A)) q j = c * (S.C ^ n * S.A) j₀ j := by
        intro n j
        simp [Matrix.mul_apply, stateR, hq]
      have hdir : ∀ j : ι, directR S q j = 0 := by
        intro j; simp [directR, hq]
      by_cases hd1 : d = 1
      · refine ⟨∅, by simp, fun i' j _ => ?_⟩
        rw [tRead_fnil_apply, hdir, mul_zero, add_zero]
        apply Finset.sum_eq_zero
        intro n hn
        rw [hpow n hn (by omega), Matrix.zero_apply, zero_mul]
      · refine ⟨reach S (d - 2) j₀, ?_, fun i' j hj => ?_⟩
        · have := card_reach_le S (d - 2) j₀
          have he : d - 2 + 1 = d - 1 := by omega
          rwa [he] at this
        · rw [tRead_fnil_apply, hdir, mul_zero, add_zero]
          apply Finset.sum_eq_zero
          intro n hn
          by_cases hn' : d - 1 ≤ n
          · rw [hpow n hn hn', Matrix.zero_apply, zero_mul]
          · rw [hsum]
            have hz : (S.C ^ n * S.A) j₀ j = 0 := by
              by_contra hne
              have hn2 : n ≤ d - 2 := by omega
              exact hj (reach_mono S hn2 j₀ (mem_reach_of_ne_zero S n j₀ j hne))
            rw [hz, mul_zero, mul_zero]
  obtain ⟨J, hJ, hzero⟩ := hsupp
  calc nnzV (tRead S d (fnil S T') (i, q)) ≤ (Finset.univ ×ˢ J).card :=
        nnzV_le_card_of_zero _ _ fun p hp => by
          obtain ⟨i', j⟩ := p
          apply hzero i' j
          intro hj
          exact hp (Finset.mem_product.mpr ⟨Finset.mem_univ _, hj⟩)
    _ = d * J.card := by simp
    _ ≤ d * 2 ^ (d - 1) := Nat.mul_le_mul_left _ hJ

/-- The explicit solution for the time map `1 + t N`. -/
noncomputable def fsol (S : LinSystem k ι o s) (d : ℕ) (t : k) :
    Matrix (Fin d × Fin s) (Fin d × ι) k :=
  (∑ n ∈ Finset.range d, t ^ n • (tShift d ⊗ₖ ((1 - S.C)⁻¹ * S.C)) ^ n) *
    (((1 : Matrix (Fin d) (Fin d) k) ⊗ₖ (1 - S.C)⁻¹) *
      ((1 : Matrix (Fin d) (Fin d) k) ⊗ₖ S.A + t • (tShift d ⊗ₖ S.A)))

theorem fsol_spec (S : LinSystem k ι o s) (hS : IsUnit (1 - S.C).det) (t : k) :
    (1 - (1 + t • tShift d) ⊗ₖ S.C) * fsol S d t = (1 + t • tShift d) ⊗ₖ S.A ∧
      IsUnit (1 - (1 + t • tShift d) ⊗ₖ S.C).det := by
  have hG : (1 - S.C) * (1 - S.C)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hS
  -- the nilpotent part `E = N ⊗ (G C)`
  have hE : (tShift d ⊗ₖ ((1 - S.C)⁻¹ * S.C)) ^ d = 0 := by
    rw [kron_pow, tShift_pow_self, Matrix.zero_kronecker]
  -- factorization of `1 - R ⊗ C`
  have h1 : ((1 : Matrix (Fin d) (Fin d) k) ⊗ₖ (1 - S.C)) * (tShift d ⊗ₖ ((1 - S.C)⁻¹ * S.C)) =
      tShift d ⊗ₖ S.C := by
    rw [kron_mul_kron, Matrix.one_mul, ← Matrix.mul_assoc, hG, Matrix.one_mul]
  have hfac : 1 - (1 + t • tShift d) ⊗ₖ S.C =
      ((1 : Matrix (Fin d) (Fin d) k) ⊗ₖ (1 - S.C)) *
        (1 - t • (tShift d ⊗ₖ ((1 - S.C)⁻¹ * S.C))) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, h1, Matrix.add_kronecker,
      Matrix.smul_kronecker, kron_sub_right, Matrix.one_kronecker_one]
    abel
  -- the geometric sum inverts `1 - t E`
  have hinv : (1 - t • (tShift d ⊗ₖ ((1 - S.C)⁻¹ * S.C))) *
      (∑ n ∈ Finset.range d, t ^ n • (tShift d ⊗ₖ ((1 - S.C)⁻¹ * S.C)) ^ n) = 1 := by
    have hstep : ∀ n : ℕ, (t • (tShift d ⊗ₖ ((1 - S.C)⁻¹ * S.C))) *
        (t ^ n • (tShift d ⊗ₖ ((1 - S.C)⁻¹ * S.C)) ^ n) =
        t ^ (n + 1) • (tShift d ⊗ₖ ((1 - S.C)⁻¹ * S.C)) ^ (n + 1) := by
      intro n
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_succ', ← pow_succ']
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sum]
    rw [Finset.sum_congr rfl fun n _ => hstep n, ← Finset.sum_sub_distrib]
    have htel := Finset.sum_range_sub'
      (fun n : ℕ => t ^ n • (tShift d ⊗ₖ ((1 - S.C)⁻¹ * S.C)) ^ n) d
    rw [htel, hE, smul_zero, sub_zero, pow_zero, pow_zero, one_smul]
  have hsol : (1 - (1 + t • tShift d) ⊗ₖ S.C) * fsol S d t = (1 + t • tShift d) ⊗ₖ S.A := by
    rw [hfac, fsol, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - _), hinv, Matrix.one_mul,
      ← Matrix.mul_assoc, kron_mul_kron, Matrix.one_mul, hG, Matrix.one_kronecker_one,
      Matrix.one_mul, Matrix.add_kronecker, Matrix.smul_kronecker]
  refine ⟨hsol, ?_⟩
  rw [hfac]
  apply Matrix.isUnit_det_of_right_inverse
    (B := (∑ n ∈ Finset.range d, t ^ n • (tShift d ⊗ₖ ((1 - S.C)⁻¹ * S.C)) ^ n) *
      ((1 : Matrix (Fin d) (Fin d) k) ⊗ₖ (1 - S.C)⁻¹))
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (1 - _), hinv, Matrix.one_mul, kron_mul_kron,
    Matrix.one_mul, hG, Matrix.one_kronecker_one]

omit [Fintype ι] in
theorem fsol_polyFam [Fintype ι] (S : LinSystem k ι o s) (d : ℕ) :
    PolyFam (fun t : k => tRead S d (fsol S d t)) := by
  unfold tRead fsol
  refine PolyFam.add (PolyFam.mul (PolyFam.const _) (PolyFam.mul ?_ ?_)) (PolyFam.const _)
  · exact PolyFam.sum _ fun n _ => PolyFam.pow_smul n _
  · exact PolyFam.mul (PolyFam.const _) (PolyFam.add (PolyFam.const _) (PolyFam.smul_id _))

theorem fsol_zero (S : LinSystem k ι o s) (hd : 1 ≤ d) :
    tRead S d (fsol S d 0) = (1 : Matrix (Fin d) (Fin d) k) ⊗ₖ S.transfer := by
  have hsum : (∑ n ∈ Finset.range d, (0 : k) ^ n •
      (tShift d ⊗ₖ ((1 - S.C)⁻¹ * S.C)) ^ n) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro n _ hn
      rw [zero_pow hn, zero_smul]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  rw [tRead, fsol, hsum, Matrix.one_mul, zero_smul, add_zero, kron_mul_kron, Matrix.one_mul,
    kron_mul_kron, Matrix.one_mul, ← Matrix.kronecker_add, transfer_eq' S, add_comm]

end Expansion

/-! ## Lemma 3.3 -/

/-- **[82, Lemma 3.3] (time expansion), over every infinite field.** Let `M ∈ C_s(h)` be the transfer
of a binary linear system over an infinite field `k` and let `d ≥ 1`. Then `I_d ⊗ M` belongs to the
Zariski closure of the sums of a matrix of rank at most `s` and a matrix with at most `d 2^{d-1}`
nonzero entries in every row. -/
theorem time_expansion {k : Type*} [Field k] [Infinite k] {s : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι k} (hM : M ∈ CsSet k s ι ι) {d : ℕ} (hd : 1 ≤ d) :
    (1 : Matrix (Fin d) (Fin d) k) ⊗ₖ M ∈
      matZariskiClosure (RankRowSparse s (d * 2 ^ (d - 1))) := by
  obtain ⟨s', hs', S, hS, rfl⟩ := hM
  have hdet : IsUnit (1 - S.C).det := (Ne.isUnit ((LinSystem.solvable_iff S).mp hS))
  have hd0 : 0 < d := hd
  have h0 := mem_matZariskiClosure_of_polyFam (S := RankRowSparse s (d * 2 ^ (d - 1)))
    (fsol_polyFam S d) (fun t ht => ?_)
  · rwa [fsol_zero S hd] at h0
  -- the decomposition at a nonzero parameter
  obtain ⟨X, Y, hnil⟩ := exists_nilpotent_rankOne (k := k) hd0 ht
  set T' := (1 + t • tShift d) - X * Y with hT'
  obtain ⟨hsolR, hUR⟩ := fsol_spec S hdet t (d := d)
  have hsolN := fnil_spec S hnil
  have hrank := rank_sub_le S hsolR hsolN hUR (X := X) (Y := Y) (sub_sub_cancel _ _)
  refine ⟨tRead S d (fsol S d t) - tRead S d (fnil S T'), tRead S d (fnil S T'),
    (sub_add_cancel _ _).symm, ?_, ?_⟩
  · have hdiff : tRead S d (fsol S d t) - tRead S d (fnil S T') =
        ((1 : Matrix (Fin d) (Fin d) k) ⊗ₖ stateR S) * (fsol S d t - fnil S T') := by
      simp only [tRead, Matrix.mul_sub]; abel
    rw [hdiff]
    exact (Matrix.rank_mul_le_right _ _).trans (hrank.trans hs')
  · intro r
    exact row_support_nil S hnil hd r

/-- **[82, Lemma 3.3] (time expansion), the package's hypothesis `BB_F_L33`, proved.** It is the case
of `time_expansion` for algebraically closed fields, which are infinite. -/
theorem BB_F_L33_holds : BB_F_L33 :=
  fun _ _ _ _ _ _ _ _ hM _ hd => time_expansion hM hd

end F82
end EpRigidity
