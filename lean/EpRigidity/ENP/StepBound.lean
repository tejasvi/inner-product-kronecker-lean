import EpRigidity.ENP.Asymptotics

/-!
# Paper I §6.7: the step bound of the guess-and-check algorithm is `2^{(1/2 + 4ε) n} n^{O(log n)}`

* `stepBound c S N P X n`: the bound on the steps of the guess and the check in terms of the number
  `S` of gates, the number `N` of variables, `P ≥ 2^{ℓ₂}` and the Sum-Product time `X`.
* `Sb, Nb, Pb, Xb`: upper bounds for `S = ⌊2^{ε m(n)}⌋ + 1`, `ν`, `2^{ℓ₂}` and
  `2^{ν/2} ν^{c}` in terms of `n`.
* `qpe_stepBound`: `stepBound c (Sb n) (Nb n) (Pb n) (Xb n) n` is `QPE (1/2 + 4ε)` for
  `0 ≤ ε ≤ 1/8` (the `s⁴` Sum-Products of test (a) dominate; the arithmetic is `2^{8εn}` here
  because the coefficient bit lengths are bounded by `S²`, which is enough for `ε ≤ 1/8`).
-/

open Filter

namespace EpRigidity.ENP

namespace QPE

theorem const_mul {a : ℝ} {f : ℕ → ℝ} (c : ℝ) (hf : QPE a f) (hf0 : ∀ᶠ n in atTop, 0 ≤ f n) :
    QPE a (fun n => c * f n) := by
  have hc : QPE 0 (fun _ => |c|) := const |c|
  have h := mul hc hf (Eventually.of_forall fun _ => abs_nonneg c) hf0
  refine mono (by simp) (hf0.mono fun n hn => ?_) h
  exact mul_le_mul_of_nonneg_right (le_abs_self c) hn

theorem add' {a b : ℝ} {f g : ℕ → ℝ} (hf : QPE a f) (hg : QPE b g) :
    QPE (max a b) (fun n => f n + g n) :=
  add (mono (le_max_left a b) (Eventually.of_forall fun _ => le_rfl) hf)
    (mono (le_max_right a b) (Eventually.of_forall fun _ => le_rfl) hg)

theorem pow {a : ℝ} {f : ℕ → ℝ} (hf : QPE a f) (hf0 : ∀ᶠ n in atTop, 0 ≤ f n) (k : ℕ) :
    QPE (k * a) (fun n => f n ^ k) := by
  induction k with
  | zero =>
    refine mono (by simp) (Eventually.of_forall fun n => ?_) (const 1)
    simp
  | succ k ih =>
    have h := mul ih hf (hf0.mono fun n hn => pow_nonneg hn k) hf0
    refine mono (le_of_eq (by push_cast; ring)) (Eventually.of_forall fun n => ?_) h
    simp only [pow_succ, le_refl]

theorem le_exp {a b : ℝ} {f : ℕ → ℝ} (hf : QPE a f) (hab : a ≤ b) : QPE b f :=
  mono hab (Eventually.of_forall fun _ => le_rfl) hf

end QPE

/-! ### The bound functions -/

/-- The step bound: the Sum-Products of the tests (a) and (b), the arithmetic and bookkeeping per
term, and the overhead of the check and of the guess. -/
noncomputable def stepBound (c : ℕ) (S N P X : ℝ) (n : ℕ) : ℝ :=
  c * ((S ^ 2 + S ^ 3 + S ^ 4) * X + P * (S + 1) ^ 3 * X) +
    c * ((S ^ 2 + S ^ 3 + S ^ 4) + P * (S + 1) ^ 3) *
      ((4 * (S ^ 2 + 2) + N + c) ^ 2 + ((n : ℝ) + 2) ^ c) +
    2 * c * ((n : ℝ) + 2) ^ c * ((n : ℝ) + ((S ^ 2 + 2) + S * ((S ^ 2 + 2) + ((N + 1) ^ 2 + 2) +
      N * ((N + 1) ^ 2 + 2))) + 2) ^ 2

/-- An upper bound for `S = ⌊2^{ε m(n)}⌋ + 1` when `m(n) ≤ n + C Lg n`. -/
noncomputable def Sb (ε : ℝ) (C n : ℕ) : ℝ := (2 : ℝ) ^ (ε * ((n : ℝ) + C * Lg n)) + 1

/-- An upper bound for `ν = ℓ₁ + ℓ₂` when `ℓ₁ = n + c` and `ℓ₂ ≤ c log₂ n + c`. -/
def Nb (c n : ℕ) : ℕ := n + 2 * c + c * Lg n

/-- An upper bound for `2^{ℓ₂}`. -/
def Pb (c n : ℕ) : ℕ := 2 ^ (c * Lg n + c)

/-- The Sum-Product time bound `2^{N/2} N^{c'}` at `N = Nb c n`. -/
noncomputable def Xb (c c' n : ℕ) : ℝ := (2 : ℝ) ^ ((Nb c n : ℝ) / 2) * (Nb c n : ℝ) ^ c'

theorem Lg_le (n : ℕ) : Lg n ≤ n + 2 := by
  unfold Lg
  have := Nat.log_lt_self 2 (show n + 2 ≠ 0 by omega)
  omega

theorem Lg_le_sq (n : ℕ) : (Lg n : ℝ) ≤ (Lg n : ℝ) ^ 2 := by
  have h : (1 : ℝ) ≤ Lg n := by exact_mod_cast one_le_Lg n
  nlinarith

theorem qpe_Sb {ε : ℝ} (hε : 0 ≤ ε) (C : ℕ) : QPE ε (Sb ε C) := by
  set K := ⌈ε * C⌉₊ with hKdef
  have h1 : QPE (ε + 0) (fun n => (2 : ℝ) ^ (ε * n) * (2 : ℝ) ^ (K * Lg n ^ 2)) :=
    QPE.mul (QPE.exp ε) (QPE.qpoly K) (Eventually.of_forall fun n => by positivity)
      (Eventually.of_forall fun n => by positivity)
  have h2 : QPE ε (fun n => (2 : ℝ) ^ (ε * n) * (2 : ℝ) ^ (K * Lg n ^ 2) + 1) :=
    QPE.add (QPE.le_exp h1 (by simp)) (QPE.le_exp (QPE.const 1) hε)
  refine QPE.mono le_rfl (Eventually.of_forall fun n => ?_) h2
  unfold Sb
  have hK : ε * C ≤ K := Nat.le_ceil _
  have hL0 : (0 : ℝ) ≤ Lg n := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hexp : ε * ((n : ℝ) + C * Lg n) ≤ ε * n + ((K * Lg n ^ 2 : ℕ) : ℝ) := by
    push_cast
    have e1 : ε * C * Lg n ≤ K * Lg n := mul_le_mul_of_nonneg_right hK hL0
    have e2 : (K : ℝ) * Lg n ≤ K * (Lg n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (Lg_le_sq n) hK0
    nlinarith
  have hpow : (2 : ℝ) ^ (ε * ((n : ℝ) + C * Lg n)) ≤
      (2 : ℝ) ^ (ε * n) * (2 : ℝ) ^ (K * Lg n ^ 2) := by
    rw [← Real.rpow_natCast (2 : ℝ) (K * Lg n ^ 2), ← Real.rpow_add two_pos]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two hexp
  linarith

theorem qpe_Nb (c : ℕ) : QPE 0 (fun n => (Nb c n : ℝ)) := by
  have h := QPE.const_mul ((3 * c + 1 : ℕ) : ℝ) (QPE.poly 1)
    (Eventually.of_forall fun n => by positivity)
  refine QPE.mono le_rfl (Eventually.of_forall fun n => ?_) h
  have hL := Lg_le n
  simp only [Nb, pow_one]
  have : (Nb c n : ℝ) = (n + 2 * c + c * Lg n : ℕ) := rfl
  have hle : n + 2 * c + c * Lg n ≤ (3 * c + 1) * (n + 2) := by nlinarith
  exact_mod_cast hle

theorem qpe_Pb (c : ℕ) : QPE 0 (fun n => (Pb c n : ℝ)) := by
  have h := QPE.const_mul ((2 ^ c : ℕ) : ℝ) (QPE.qpoly c)
    (Eventually.of_forall fun n => by positivity)
  refine QPE.mono le_rfl (Eventually.of_forall fun n => ?_) h
  simp only [Pb]
  have hL : Lg n ≤ Lg n ^ 2 := by nlinarith [one_le_Lg n]
  have hle : 2 ^ (c * Lg n + c) ≤ 2 ^ c * 2 ^ (c * Lg n ^ 2) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  exact_mod_cast hle

theorem qpe_Xb (c c' : ℕ) : QPE (1 / 2) (Xb c c') := by
  -- `2^{Nb/2} ≤ 2^{n/2} 2^{2c Lg²}`
  have h1 : QPE (1 / 2 + 0) (fun n => (2 : ℝ) ^ ((1 / 2 : ℝ) * n) * (2 : ℝ) ^ (2 * c * Lg n ^ 2)) :=
    QPE.mul (QPE.exp (1 / 2)) (QPE.qpoly (2 * c)) (Eventually.of_forall fun n => by positivity)
      (Eventually.of_forall fun n => by positivity)
  have h2 : QPE (0 * 1) (fun n => (Nb c n : ℝ) ^ c') := by
    simpa using QPE.pow (qpe_Nb c) (Eventually.of_forall fun n => by positivity) c'
  have h3 := QPE.mul h1 h2 (Eventually.of_forall fun n => by positivity)
    (Eventually.of_forall fun n => by positivity)
  refine QPE.mono (by norm_num) (Eventually.of_forall fun n => ?_) h3
  simp only [Xb]
  have hexp : (Nb c n : ℝ) / 2 ≤ (1 / 2 : ℝ) * n + ((2 * c * Lg n ^ 2 : ℕ) : ℝ) := by
    have hL := Lg_le_sq n
    have hL1 : (1 : ℝ) ≤ Lg n := by exact_mod_cast one_le_Lg n
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    simp only [Nb]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hL hc0, mul_le_mul_of_nonneg_left hL1 hc0]
  have hpow : (2 : ℝ) ^ ((Nb c n : ℝ) / 2) ≤
      (2 : ℝ) ^ ((1 / 2 : ℝ) * n) * (2 : ℝ) ^ (2 * c * Lg n ^ 2) := by
    rw [← Real.rpow_natCast (2 : ℝ) (2 * c * Lg n ^ 2), ← Real.rpow_add two_pos]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two hexp
  exact mul_le_mul_of_nonneg_right hpow (by positivity)

/-- **The step bound is `QPE (1/2 + 4ε)`** for `0 ≤ ε ≤ 1/8`. -/
theorem qpe_stepBound {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 8) (c₁ c₂ c₃ C : ℕ) :
    QPE (1 / 2 + 4 * ε)
      (fun n => stepBound c₃ (Sb ε C n) (Nb c₁ n) (Pb c₁ n) (Xb c₁ c₂ n) n) := by
  -- nonnegativity
  have hS0 : ∀ n, 0 ≤ Sb ε C n := fun n => by unfold Sb; positivity
  have hN0 : ∀ n, (0 : ℝ) ≤ Nb c₁ n := fun n => Nat.cast_nonneg _
  have hP0 : ∀ n, (0 : ℝ) ≤ Pb c₁ n := fun n => Nat.cast_nonneg _
  have hX0 : ∀ n, 0 ≤ Xb c₁ c₂ n := fun n => by unfold Xb; positivity
  have ev : ∀ {f : ℕ → ℝ}, (∀ n, 0 ≤ f n) → ∀ᶠ n in atTop, 0 ≤ f n :=
    fun h => Eventually.of_forall h
  -- building blocks
  have hS := qpe_Sb hε0 C
  have hN := qpe_Nb c₁
  have hP := qpe_Pb c₁
  have hX := qpe_Xb c₁ c₂
  have hS2 : QPE (2 * ε) (fun n => Sb ε C n ^ 2) := by simpa using QPE.pow hS (ev hS0) 2
  have hS3 : QPE (3 * ε) (fun n => Sb ε C n ^ 3) := by simpa using QPE.pow hS (ev hS0) 3
  have hS4 : QPE (4 * ε) (fun n => Sb ε C n ^ 4) := by simpa using QPE.pow hS (ev hS0) 4
  have hSsum0 : ∀ n, 0 ≤ Sb ε C n ^ 2 + Sb ε C n ^ 3 + Sb ε C n ^ 4 := fun n => by
    have := hS0 n; positivity
  have hSsum : QPE (4 * ε) (fun n => Sb ε C n ^ 2 + Sb ε C n ^ 3 + Sb ε C n ^ 4) :=
    QPE.add (QPE.add (hS2.le_exp (by linarith)) (hS3.le_exp (by linarith))) hS4
  have hS10 : ∀ n, 0 ≤ Sb ε C n + 1 := fun n => by have := hS0 n; positivity
  have hS1 : QPE ε (fun n => Sb ε C n + 1) := QPE.add hS ((QPE.const 1).le_exp hε0)
  have hS13 : QPE (3 * ε) (fun n => (Sb ε C n + 1) ^ 3) := by
    simpa using QPE.pow hS1 (ev hS10) 3
  have hS130 : ∀ n, 0 ≤ (Sb ε C n + 1) ^ 3 := fun n => pow_nonneg (hS10 n) 3
  have hPS0 : ∀ n, 0 ≤ (Pb c₁ n : ℝ) * (Sb ε C n + 1) ^ 3 := fun n =>
    mul_nonneg (hP0 n) (hS130 n)
  have hPS : QPE (3 * ε) (fun n => (Pb c₁ n : ℝ) * (Sb ε C n + 1) ^ 3) := by
    simpa using QPE.mul hP hS13 (ev hP0) (ev hS130)
  -- term 1: `(S² + S³ + S⁴) X`
  have t1 : QPE (4 * ε + 1 / 2)
      (fun n => (Sb ε C n ^ 2 + Sb ε C n ^ 3 + Sb ε C n ^ 4) * Xb c₁ c₂ n) :=
    QPE.mul hSsum hX (ev hSsum0) (ev hX0)
  -- term 2: `P (S + 1)³ X`
  have t2 : QPE (3 * ε + 1 / 2) (fun n => (Pb c₁ n : ℝ) * (Sb ε C n + 1) ^ 3 * Xb c₁ c₂ n) :=
    QPE.mul hPS hX (ev hPS0) (ev hX0)
  -- term 3: the arithmetic
  have hT0 : ∀ n, 0 ≤ (Sb ε C n ^ 2 + Sb ε C n ^ 3 + Sb ε C n ^ 4) +
      (Pb c₁ n : ℝ) * (Sb ε C n + 1) ^ 3 := fun n => add_nonneg (hSsum0 n) (hPS0 n)
  have hT : QPE (4 * ε) (fun n => (Sb ε C n ^ 2 + Sb ε C n ^ 3 + Sb ε C n ^ 4) +
      (Pb c₁ n : ℝ) * (Sb ε C n + 1) ^ 3) :=
    QPE.add hSsum (hPS.le_exp (by linarith))
  have hLj0 : ∀ n, 0 ≤ Sb ε C n ^ 2 + 2 := fun n => by positivity
  have hLj : QPE (2 * ε) (fun n => Sb ε C n ^ 2 + 2) :=
    QPE.add hS2 ((QPE.const 2).le_exp (by linarith))
  have hB0 : ∀ n, 0 ≤ 4 * (Sb ε C n ^ 2 + 2) + (Nb c₁ n : ℝ) + c₃ := fun n => by
    have := hN0 n; positivity
  have hB : QPE (2 * ε) (fun n => 4 * (Sb ε C n ^ 2 + 2) + (Nb c₁ n : ℝ) + c₃) := by
    have a1 : QPE (2 * ε) (fun n => 4 * (Sb ε C n ^ 2 + 2)) := QPE.const_mul 4 hLj (ev hLj0)
    exact QPE.add (QPE.add a1 (hN.le_exp (by linarith)))
      ((QPE.const (c₃ : ℝ)).le_exp (by linarith))
  have hB2 : QPE (4 * ε) (fun n => (4 * (Sb ε C n ^ 2 + 2) + (Nb c₁ n : ℝ) + c₃) ^ 2) := by
    have h := QPE.pow hB (ev hB0) 2
    exact h.le_exp (by push_cast; linarith)
  have hB20 : ∀ n, 0 ≤ (4 * (Sb ε C n ^ 2 + 2) + (Nb c₁ n : ℝ) + c₃) ^ 2 := fun n =>
    pow_nonneg (hB0 n) 2
  have hBp : QPE (4 * ε) (fun n => (4 * (Sb ε C n ^ 2 + 2) + (Nb c₁ n : ℝ) + c₃) ^ 2 +
      ((n : ℝ) + 2) ^ c₃) := QPE.add hB2 ((QPE.poly c₃).le_exp (by linarith))
  have hBp0 : ∀ n : ℕ, 0 ≤ (4 * (Sb ε C n ^ 2 + 2) + (Nb c₁ n : ℝ) + c₃) ^ 2 +
      ((n : ℝ) + 2) ^ c₃ := fun n => add_nonneg (hB20 n) (by positivity)
  have t3 : QPE (8 * ε) (fun n => (c₃ : ℝ) * ((Sb ε C n ^ 2 + Sb ε C n ^ 3 + Sb ε C n ^ 4) +
      (Pb c₁ n : ℝ) * (Sb ε C n + 1) ^ 3) *
      ((4 * (Sb ε C n ^ 2 + 2) + (Nb c₁ n : ℝ) + c₃) ^ 2 + ((n : ℝ) + 2) ^ c₃)) := by
    have h := QPE.mul hT hBp (ev hT0) (ev hBp0)
    have h' := QPE.const_mul (c₃ : ℝ) h (ev fun n => mul_nonneg (hT0 n) (hBp0 n))
    exact QPE.mono (by linarith) (Eventually.of_forall fun n => le_of_eq (by ring)) h'
  -- term 5: the description length squared
  have hLw0 : ∀ n, 0 ≤ ((Nb c₁ n : ℝ) + 1) ^ 2 + 2 := fun n => by positivity
  have hLw : QPE 0 (fun n => ((Nb c₁ n : ℝ) + 1) ^ 2 + 2) := by
    have h := QPE.pow (QPE.add hN (QPE.const 1)) (ev fun n => by have := hN0 n; positivity) 2
    exact QPE.add (by simpa using h) (QPE.const 2)
  have hin0 : ∀ n, 0 ≤ (Sb ε C n ^ 2 + 2) + (((Nb c₁ n : ℝ) + 1) ^ 2 + 2) +
      (Nb c₁ n : ℝ) * (((Nb c₁ n : ℝ) + 1) ^ 2 + 2) := fun n => by have := hN0 n; positivity
  have hinner : QPE (2 * ε) (fun n => (Sb ε C n ^ 2 + 2) + (((Nb c₁ n : ℝ) + 1) ^ 2 + 2) +
      (Nb c₁ n : ℝ) * (((Nb c₁ n : ℝ) + 1) ^ 2 + 2)) := by
    have hNLw := QPE.mul hN hLw (ev hN0) (ev hLw0)
    exact QPE.add (QPE.add hLj (hLw.le_exp (by linarith))) (hNLw.le_exp (by linarith))
  have hn : QPE 0 (fun n => (n : ℝ)) :=
    QPE.mono le_rfl (Eventually.of_forall fun n => by norm_num) (QPE.poly 1)
  have hlen0 : ∀ n : ℕ, 0 ≤ (n : ℝ) + ((Sb ε C n ^ 2 + 2) + Sb ε C n * ((Sb ε C n ^ 2 + 2) +
      (((Nb c₁ n : ℝ) + 1) ^ 2 + 2) + (Nb c₁ n : ℝ) * (((Nb c₁ n : ℝ) + 1) ^ 2 + 2))) + 2 :=
    fun n => by have := hS0 n; have := hin0 n; positivity
  have hlen : QPE (3 * ε) (fun n => (n : ℝ) + ((Sb ε C n ^ 2 + 2) + Sb ε C n * ((Sb ε C n ^ 2 + 2) +
      (((Nb c₁ n : ℝ) + 1) ^ 2 + 2) + (Nb c₁ n : ℝ) * (((Nb c₁ n : ℝ) + 1) ^ 2 + 2))) + 2) := by
    have hprod := QPE.mul hS hinner (ev hS0) (ev hin0)
    exact QPE.add (QPE.add (hn.le_exp (by linarith))
      (QPE.add (hLj.le_exp (by linarith)) (hprod.le_exp (by linarith))))
      ((QPE.const 2).le_exp (by linarith))
  have t5 : QPE (6 * ε) (fun n => 2 * (c₃ : ℝ) * ((n : ℝ) + 2) ^ c₃ * ((n : ℝ) +
      ((Sb ε C n ^ 2 + 2) + Sb ε C n * ((Sb ε C n ^ 2 + 2) + (((Nb c₁ n : ℝ) + 1) ^ 2 + 2) +
      (Nb c₁ n : ℝ) * (((Nb c₁ n : ℝ) + 1) ^ 2 + 2))) + 2) ^ 2) := by
    have h := QPE.pow hlen (ev hlen0) 2
    have h2 := QPE.mul (QPE.poly c₃) h (ev fun n => by positivity) (ev fun n => pow_nonneg (hlen0 n) 2)
    have h' := QPE.const_mul (2 * (c₃ : ℝ)) h2
      (ev fun n => mul_nonneg (by positivity) (pow_nonneg (hlen0 n) 2))
    refine QPE.mono (by push_cast; linarith) (Eventually.of_forall fun n => le_of_eq (by ring)) h'
  -- term 1: `c ((S² + S³ + S⁴) X + P (S + 1)³ X)`
  have t12 : QPE (4 * ε + 1 / 2) (fun n => (c₃ : ℝ) * ((Sb ε C n ^ 2 + Sb ε C n ^ 3 +
      Sb ε C n ^ 4) * Xb c₁ c₂ n + (Pb c₁ n : ℝ) * (Sb ε C n + 1) ^ 3 * Xb c₁ c₂ n)) :=
    QPE.const_mul (c₃ : ℝ) (QPE.add t1 (t2.le_exp (by linarith)))
      (ev fun n => add_nonneg (mul_nonneg (hSsum0 n) (hX0 n)) (mul_nonneg (hPS0 n) (hX0 n)))
  -- assemble
  have hsum := QPE.add (QPE.add (t12.le_exp (le_refl _)) (t3.le_exp (by linarith)))
    (t5.le_exp (by linarith))
  refine QPE.mono (by linarith) (Eventually.of_forall fun n => le_of_eq ?_) hsum
  simp only [stepBound]

end EpRigidity.ENP
