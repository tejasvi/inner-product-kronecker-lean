import EpRigidity.Proofs.M.Basic

/-!
# Theorem M: Lemma 3.26 (Newton's formula and a determinant that is a power of `q`)

If `Ψ : {0, …, U} → 𝔽_p` satisfies `∑_{i ≤ m₀} (−1)^i binom(m₀, i) Ψ(n+i) = 0` for
`0 ≤ n ≤ U − m₀`, vanishes on an arithmetic progression of step `q` inside `{0, …, U}`,
`U ≥ q m₀` and `p ∤ q`, then `Ψ ≡ 0`.

Newton's forward-difference formula (Mathlib `shift_eq_sum_fwdDiff_iter`) gives
`Ψ(t) = ∑_{i < m₀} α_i binom(t, i)`; the matrix `(binom(a_l, i))` at `a_l = s₀ + l q` has
determinant `q^N` (Mathlib's determinant of a matrix of monic polynomials, applied to the descending
Pochhammer symbols, and `descFactorial = i! · choose`).
-/

open Finset Matrix

namespace EpRigidity

namespace ThmM

/-- `∏_{j < n} j! = sf(n−1)`, in the form needed below. -/
theorem prod_factorial_fin (n : ℕ) :
    (∏ j : Fin (n + 1), ((j : ℕ).factorial : ℤ)) = (n.superFactorial : ℤ) := by
  induction n with
  | zero => simp [Nat.superFactorial_zero]
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last]
    rw [ih, Nat.superFactorial_succ]
    push_cast
    ring

/-- The binomial matrix at an arithmetic progression has determinant a power of the step. -/
theorem det_choose_ap (n s₀ q : ℕ) :
    ∃ N : ℕ, (Matrix.of fun (l j : Fin (n + 1)) =>
      (((s₀ + l * q : ℕ).choose j : ℕ) : ℤ)).det = (q : ℤ) ^ N := by
  set a : Fin (n + 1) → ℕ := fun l => s₀ + l * q
  have hV := det_eval_matrixOfPolynomials_eq_det_vandermonde (fun l => (a l : ℤ))
    (fun j => descPochhammer ℤ j) (fun j => descPochhammer_natDegree ℤ j)
    (fun j => monic_descPochhammer ℤ j)
  have hscale : (Matrix.of fun l j : Fin (n + 1) => (descPochhammer ℤ j).eval (a l : ℤ)).det =
      (∏ j : Fin (n + 1), ((j : ℕ).factorial : ℤ)) *
        (Matrix.of fun (l j : Fin (n + 1)) => (((a l).choose j : ℕ) : ℤ)).det := by
    rw [← det_mul_row]
    congr 1
    ext l j
    simp only [Matrix.of_apply]
    rw [descPochhammer_eval_eq_descFactorial ℤ (a l) j, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    ring
  -- the Vandermonde determinant at an arithmetic progression
  have hVap : (Matrix.vandermonde fun l => (a l : ℤ)).det =
      (q : ℤ) ^ (∑ i : Fin (n + 1), (Finset.Ioi i).card) *
        (Matrix.vandermonde fun l : Fin (n + 1) => ((l : ℕ) : ℤ)).det := by
    rw [det_vandermonde, det_vandermonde, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [a]
    push_cast
    ring
  have hid := det_vandermonde_id_eq_superFactorial (R := ℤ) n
  rw [← prod_factorial_fin] at hid
  refine ⟨∑ i : Fin (n + 1), (Finset.Ioi i).card, ?_⟩
  have hF : (∏ j : Fin (n + 1), ((j : ℕ).factorial : ℤ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => by exact_mod_cast (Nat.factorial_pos _).ne'
  have := hV.symm.trans (hVap.trans (by rw [hid]))
  rw [hscale] at this
  -- `F · det B = q^N · F`
  have h2 : (∏ j : Fin (n + 1), ((j : ℕ).factorial : ℤ)) *
      (Matrix.of fun (l j : Fin (n + 1)) => (((a l).choose j : ℕ) : ℤ)).det =
      (∏ j : Fin (n + 1), ((j : ℕ).factorial : ℤ)) *
        (q : ℤ) ^ (∑ i : Fin (n + 1), (Finset.Ioi i).card) := by
    rw [this]
    ring
  exact mul_left_cancel₀ hF h2

/-- **Lemma 3.26.** -/
theorem newton_vanish {p : ℕ} [hp : Fact p.Prime] (q m₀ U : ℕ) (hpq : ¬ p ∣ q) (hm₀ : 1 ≤ m₀)
    (hU : q * m₀ ≤ U) (Ψ : ℕ → ZMod p)
    (hdiff : ∀ n, n + m₀ ≤ U →
      ∑ i ∈ range (m₀ + 1), ((-1 : ZMod p) ^ i * (m₀.choose i : ZMod p)) * Ψ (n + i) = 0)
    (t₀ : ℕ) (hvan : ∀ t ≤ U, t % q = t₀ % q → Ψ t = 0) :
    ∀ t ≤ U, Ψ t = 0 := by
  have hq0 : q ≠ 0 := fun h => hpq (h ▸ dvd_zero p)
  -- (1) the `m₀`-th forward difference vanishes on `[0, U - m₀]`
  have hΔ : ∀ n, n + m₀ ≤ U → ((fwdDiff 1)^[m₀] Ψ) n = 0 := by
    intro n hn
    rw [fwdDiff_iter_eq_sum_shift]
    have h := hdiff n hn
    have hterm : ∀ k ∈ range (m₀ + 1), ((-1 : ℤ) ^ (m₀ - k) * (m₀.choose k : ℤ)) • Ψ (n + k • 1) =
        (-1 : ZMod p) ^ m₀ * (((-1 : ZMod p) ^ k * (m₀.choose k : ZMod p)) * Ψ (n + k)) := by
      intro k hk
      have hk' : k ≤ m₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [zsmul_eq_mul, smul_eq_mul, mul_one]
      push_cast
      have hs : ((-1 : ZMod p) ^ (m₀ - k)) = (-1) ^ m₀ * (-1) ^ k := by
        have e : m₀ = (m₀ - k) + k := by omega
        conv_rhs => rw [e, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]
        simp
      rw [hs]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, h, mul_zero]
  -- (2) higher differences at `0` vanish
  have hΔi : ∀ i, m₀ ≤ i → i ≤ U → ((fwdDiff 1)^[i] Ψ) 0 = 0 := by
    intro i hi1 hi2
    obtain ⟨d, rfl⟩ : ∃ d, i = d + m₀ := ⟨i - m₀, by omega⟩
    rw [Function.iterate_add_apply, fwdDiff_iter_eq_sum_shift]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hΔ (0 + k • 1) (by simp; omega), smul_zero]
  -- (3) Newton: `Ψ t = ∑_{j < m₀} binom(t, j) α_j`
  set α : ℕ → ZMod p := fun j => ((fwdDiff 1)^[j] Ψ) 0 with hα
  have hrep : ∀ t ≤ U, Ψ t = ∑ j ∈ range m₀, ((t.choose j : ℕ) : ZMod p) * α j := by
    intro t ht
    have h := shift_eq_sum_fwdDiff_iter (1 : ℕ) Ψ t 0
    simp only [zero_add, smul_eq_mul, mul_one] at h
    rw [h]
    have hext : ∀ N, max (t + 1) m₀ ≤ N → ∑ k ∈ range N, ((t.choose k : ℕ) : ZMod p) * α k =
        ∑ k ∈ range (t + 1), t.choose k • ((fwdDiff 1)^[k] Ψ) 0 ∧
        ∑ k ∈ range N, ((t.choose k : ℕ) : ZMod p) * α k =
        ∑ j ∈ range m₀, ((t.choose j : ℕ) : ZMod p) * α j := by
      intro N hN
      constructor
      · rw [← Finset.sum_range_add_sum_Ico _ (show t + 1 ≤ N by omega)]
        rw [Finset.sum_eq_zero (s := Ico (t + 1) N) (fun k hk => by
          rw [Nat.choose_eq_zero_of_lt (by have := (Finset.mem_Ico.mp hk).1; omega)]
          simp)]
        rw [add_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [nsmul_eq_mul]
      · rw [← Finset.sum_range_add_sum_Ico _ (show m₀ ≤ N by omega)]
        rw [Finset.sum_eq_zero (s := Ico m₀ N) (fun k hk => by
          have hk1 := (Finset.mem_Ico.mp hk).1
          by_cases hkt : k ≤ t
          · rw [hα]
            simp only
            rw [hΔi k hk1 (by omega), mul_zero]
          · rw [Nat.choose_eq_zero_of_lt (by omega)]
            simp)]
        rw [add_zero]
    obtain ⟨h1, h2⟩ := hext (max (t + 1) m₀) le_rfl
    rw [← h1, h2]
  -- (4) vanishing on the progression `a_l = s₀ + l q`, `l < m₀`
  obtain ⟨n, rfl⟩ : ∃ n, m₀ = n + 1 := ⟨m₀ - 1, by omega⟩
  set s₀ := t₀ % q with hs₀
  have hs₀q : s₀ < q := Nat.mod_lt _ (Nat.pos_of_ne_zero hq0)
  have hap : ∀ l : Fin (n + 1), ∑ j : Fin (n + 1),
      (((s₀ + l * q : ℕ).choose j : ℕ) : ZMod p) * α j = 0 := by
    intro l
    have hl : (l : ℕ) ≤ n := Nat.lt_succ_iff.mp l.isLt
    have hle : s₀ + l * q ≤ U := by
      have : s₀ + (l : ℕ) * q < q * (n + 1) := by nlinarith
      omega
    have hz := hvan (s₀ + l * q) hle (by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs₀q])
    rw [hrep _ hle] at hz
    rw [← hz, Finset.sum_range]
  -- (5) the determinant is nonzero mod `p`
  obtain ⟨N, hN⟩ := det_choose_ap n s₀ q
  set B : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod p) :=
    Matrix.of fun l j => (((s₀ + l * q : ℕ).choose j : ℕ) : ZMod p) with hB
  have hdetB : B.det ≠ 0 := by
    have : B = (Matrix.of fun (l j : Fin (n + 1)) =>
        (((s₀ + l * q : ℕ).choose j : ℕ) : ℤ)).map (Int.castRingHom (ZMod p)) := by
      ext l j
      simp [hB]
    rw [this, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hN, map_pow]
    refine pow_ne_zero _ ?_
    simp only [eq_intCast, Int.cast_natCast]
    exact fun h => hpq ((ZMod.natCast_eq_zero_iff q p).mp h)
  have hmul : B *ᵥ (fun j : Fin (n + 1) => α j) = 0 := by
    ext l
    simp only [Matrix.mulVec, dotProduct, hB, Matrix.of_apply, Pi.zero_apply]
    exact hap l
  have hα0 := Matrix.eq_zero_of_mulVec_eq_zero hdetB hmul
  intro t ht
  rw [hrep t ht]
  refine Finset.sum_eq_zero fun j hj => ?_
  have := congrFun hα0 ⟨j, Finset.mem_range.mp hj⟩
  simp only [Pi.zero_apply] at this
  rw [this, mul_zero]

end ThmM

end EpRigidity
