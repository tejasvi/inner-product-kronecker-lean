import EpRigidity.ENP.Tests
import EpRigidity.ENP.RationalCoeff
import EpRigidity.ENP.IntegerWeights
import EpRigidity.ENP.Circuits
import EpRigidity.ENP.Asymptotics

/-!
# Paper I §6.7: from a circuit to an admissible description, the tests, and the weight bounds

* `desc_of_exactSumThr`: an exact SUM∘THR circuit with `s` gates computing `f` on `{0,1}^ν` gives a
  description `D` with `s + 1` integer gates (weights at most `(ν+1)!`), coefficients at most
  `(s+1)!`, `j₀ ≠ 0` and `J = j₀ [f]` (rational coefficients, then integer weights).
* `sat_of_tests`, `tests_of_wit`: the tests (a) and (b) with the true Sum-Products pass iff the
  described function is a satisfying assignment.
* `testA_congr`, `testB_congr`: the tests only use the Sum-Products of the listed gates.
* `factorial_succ_le_pow`: `(ν + 1)! ≤ ν^ν` for `ν ≥ 3` (test (a): weights at most `h^h`).
* `eventually_succ_mul_factorial_le`: `(ν + 1)(ν + 1)! ≤ ℓ₁^{ℓ₁}` for large `n` (test (b)), for
  `ℓ₁ = n + c₁` and `ν ≤ ℓ₁ + c₂ log₂ n + c₂`.
* `ilen` and description-length bounds.
-/

open Filter

namespace EpRigidity.ENP

theorem IGate.Bdd.mono {h : ℕ} {g : IGate h} {B B' : ℤ} (hg : g.Bdd B) (hBB' : B ≤ B') :
    g.Bdd B' :=
  ⟨fun i => le_trans (hg.1 i) hBB', le_trans hg.2 hBB'⟩

/-! ### From a circuit to a description -/

theorem thr_eq_zero_or_one {m : ℕ} (G : Gate1 m) (z : BVec m) : G.thr z = 0 ∨ G.thr z = 1 := by
  unfold Gate1.thr; split_ifs <;> simp

theorem desc_of_exactSumThr {ν s : ℕ} {f : BVec ν → Bool} (h : ExactSumThr ν s f) :
    ∃ D : Desc ν, D.s = s + 1 ∧ D.j₀ ≠ 0 ∧ |D.j₀| ≤ ((s + 1).factorial : ℤ) ∧
      (∀ t, |D.j t| ≤ ((s + 1).factorial : ℤ)) ∧ (∀ t, (D.g t).Bdd ((ν + 1).factorial : ℤ)) ∧
      ∀ z, D.J z = D.j₀ * (if f z then 1 else 0) := by
  classical
  obtain ⟨c₀, c, G, hG⟩ := h
  -- the `s + 1` functions `1, g_1, …, g_s` and their coefficients
  let gf : Fin (s + 1) → BVec ν → ℝ := Fin.cons (fun _ => (1 : ℝ)) (fun t => (G t).thr)
  let cf : Fin (s + 1) → ℝ := Fin.cons c₀ c
  have hg01 : ∀ t z, gf t z = 0 ∨ gf t z = 1 := by
    intro t z
    induction t using Fin.cases with
    | zero => simp [gf]
    | succ t => simpa [gf] using thr_eq_zero_or_one (G t) z
  have hsum : ∀ z, (∑ t, cf t * gf t z) = if f z then (1 : ℝ) else 0 := by
    intro z
    rw [Fin.sum_univ_succ, hG z]
    simp [cf, gf]
  have hF : ∀ z, (∑ t, cf t * gf t z) = 0 ∨ (∑ t, cf t * gf t z) = 1 := by
    intro z; rw [hsum z]; split_ifs <;> simp
  obtain ⟨j, j₀, hj₀, hbd₀, hbd, hrep⟩ := rational_coefficients gf hg01 cf hF
  -- integer gates for the functions `gf t`
  have hthr : ∀ t, IsThreshold (fun z => decide (gf t z = 1)) := by
    intro t
    induction t using Fin.cases with
    | zero => exact ⟨fun _ => 0, 0, fun z => by simp [gf]⟩
    | succ t =>
      refine ⟨(G t).w, (G t).θ, fun z => ?_⟩
      simp only [gf, Fin.cons_succ, Gate1.thr, Gate1.val]
      split_ifs with hc <;> simp [hc]
  choose w θ hw hθ hiff using fun t => integer_weights (hthr t)
  have hval : ∀ t z, (((⟨w t, θ t⟩ : IGate ν).val z : ℤ) : ℝ) = gf t z := by
    intro t z
    simp only [IGate.val]
    have h := hiff t z
    rcases hg01 t z with h0 | h1
    · have hn : ¬ (θ t ≤ ∑ i, w t i * bitZ z i) := by
        intro hle; have := h.mpr hle; simp [h0] at this
      rw [ite_eq_right hn, h0]; simp
    · have hp : θ t ≤ ∑ i, w t i * bitZ z i := h.mp (by simp [h1])
      rw [ite_eq_left hp, h1]; simp
  refine ⟨⟨s + 1, j₀, j, fun t => ⟨w t, θ t⟩⟩, rfl, hj₀, hbd₀, hbd,
    fun t => ⟨fun i => hw t i, hθ t⟩, fun z => ?_⟩
  have hj0 : (j₀ : ℝ) ≠ 0 := by exact_mod_cast hj₀
  have hJ : ((∑ t, j t * (⟨w t, θ t⟩ : IGate ν).val z : ℤ) : ℝ) =
      (j₀ : ℝ) * (if f z then 1 else 0) := by
    have h1 := hrep z
    rw [hsum z] at h1
    rw [h1, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hval t z]
    field_simp
  show (∑ t, j t * (⟨w t, θ t⟩ : IGate ν).val z) = j₀ * (if f z then 1 else 0)
  have hJ' : ((∑ t, j t * (⟨w t, θ t⟩ : IGate ν).val z : ℤ) : ℝ) =
      ((j₀ * (if f z then 1 else 0) : ℤ) : ℝ) := by
    rw [hJ]; push_cast; rfl
  exact_mod_cast hJ'

/-! ### The tests with the true Sum-Products -/

theorem sat_of_tests (φ : Formula) (D : Desc φ.ν) (hj : D.j₀ ≠ 0)
    (ha : D.testA sumProd = 0) (hb : D.testB φ sumProd = 0) : ∃ Y, φ.Sat Y := by
  rw [Desc.testA_sumProd] at ha
  have hD := (Desc.sum_testA_eq_zero_iff D).mp ha
  rw [Desc.testB_sumProd] at hb
  exact ⟨D.Ybool, (Desc.sum_testB_eq_zero_iff φ D hD hj).mp hb⟩

theorem tests_of_wit (φ : Formula) (D : Desc φ.ν) (y : BVec φ.ν → Bool) (hy : φ.Sat y)
    (hj : D.j₀ ≠ 0) (hJ : ∀ z, D.J z = D.j₀ * (if y z then 1 else 0)) :
    D.testA sumProd = 0 ∧ D.testB φ sumProd = 0 := by
  have hD : ∀ z, D.J z = 0 ∨ D.J z = D.j₀ := by
    intro z; rw [hJ z]; split_ifs <;> simp
  have hj' : (0 : ℤ) ≠ D.j₀ := fun h => hj h.symm
  have hY : D.Ybool = y := by
    funext z
    simp only [Desc.Ybool, hJ z]
    cases y z <;> simp [hj, hj']
  refine ⟨?_, ?_⟩
  · rw [Desc.testA_sumProd]; exact (Desc.sum_testA_eq_zero_iff D).mpr hD
  · rw [Desc.testB_sumProd]
    refine (Desc.sum_testB_eq_zero_iff φ D hD hj).mpr ?_
    rw [hY]; exact hy

/-! ### The tests use only the Sum-Products of the listed gates -/

theorem testA_congr {h : ℕ} (D : Desc h) (O : List (IGate h) → ℤ) (B : ℤ)
    (hO : ∀ gs : List (IGate h), gs.length ≤ 4 → (∀ g ∈ gs, g.Bdd B) → O gs = sumProd gs)
    (hD : ∀ t, (D.g t).Bdd B) : D.testA O = D.testA sumProd := by
  have h2 : ∀ t₁ t₂, O [D.g t₁, D.g t₂] = sumProd [D.g t₁, D.g t₂] := by
    intro t₁ t₂
    refine hO _ (by simp) fun g hg => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> exact hD _
  have h3 : ∀ t₁ t₂ t₃, O [D.g t₁, D.g t₂, D.g t₃] = sumProd [D.g t₁, D.g t₂, D.g t₃] := by
    intro t₁ t₂ t₃
    refine hO _ (by simp) fun g hg => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> exact hD _
  have h4 : ∀ t₁ t₂ t₃ t₄, O [D.g t₁, D.g t₂, D.g t₃, D.g t₄] =
      sumProd [D.g t₁, D.g t₂, D.g t₃, D.g t₄] := by
    intro t₁ t₂ t₃ t₄
    refine hO _ (by simp) fun g hg => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> exact hD _
  simp only [Desc.testA, h2, h3, h4]

theorem litGate_bdd (φ : Formula) (D : Desc φ.ν) {B : ℤ} (hB : 0 ≤ B) (hD : ∀ t, (D.g t).Bdd B)
    (i : Fin 3) (η : BVec φ.ℓ₂) (o : Option (Fin D.s)) :
    (Desc.litGate φ D i η o).Bdd ((φ.ν + 1) * B) := by
  have hpos : (0 : ℤ) ≤ (φ.ν + 1) * B := mul_nonneg (by positivity) hB
  cases o with
  | none => exact ⟨fun _ => by simpa [Desc.litGate, IGate.one] using hpos,
      by simpa [Desc.litGate, IGate.one] using hpos⟩
  | some t => exact IGate.restrictV_bdd φ (hD t) i η

theorem testB_congr (φ : Formula) (D : Desc φ.ν) (O : List (IGate φ.ℓ₁) → ℤ) (B : ℤ)
    (hO : ∀ gs : List (IGate φ.ℓ₁), gs.length ≤ 4 → (∀ g ∈ gs, g.Bdd B) → O gs = sumProd gs)
    (hD : ∀ i η o, (Desc.litGate φ D i η o).Bdd B) : D.testB φ O = D.testB φ sumProd := by
  have h3 : ∀ η o₁ o₂ o₃, O [Desc.litGate φ D 0 η o₁, Desc.litGate φ D 1 η o₂,
      Desc.litGate φ D 2 η o₃] = sumProd [Desc.litGate φ D 0 η o₁, Desc.litGate φ D 1 η o₂,
      Desc.litGate φ D 2 η o₃] := by
    intro η o₁ o₂ o₃
    refine hO _ (by simp) fun g hg => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> exact hD _ _ _
  simp only [Desc.testB, h3]

/-! ### Factorial bounds -/

theorem two_mul_succ_le_two_pow {ν : ℕ} (h : 3 ≤ ν) : 2 * (ν + 1) ≤ 2 ^ ν := by
  induction ν, h using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; linarith

/-- `(ν + 1)! ≤ ν^ν` for `ν ≥ 3`. -/
theorem factorial_succ_le_pow {ν : ℕ} (h : 3 ≤ ν) : (ν + 1).factorial ≤ ν ^ ν := by
  have h1 := two_pow_mul_factorial_le ν
  have h2 := two_mul_succ_le_two_pow h
  have h3 : 2 ^ ν * (ν + 1).factorial ≤ 2 ^ ν * ν ^ ν := by
    calc 2 ^ ν * (ν + 1).factorial = (ν + 1) * (2 ^ ν * ν.factorial) := by
          rw [Nat.factorial_succ]; ring
      _ ≤ (ν + 1) * (2 * ν ^ ν) := Nat.mul_le_mul_left _ h1
      _ = (2 * (ν + 1)) * ν ^ ν := by ring
      _ ≤ 2 ^ ν * ν ^ ν := Nat.mul_le_mul_right _ h2
  exact Nat.le_of_mul_le_mul_left h3 (by positivity)

/-- `(ν + 1)(ν + 1)! ≤ ℓ₁^{ℓ₁}` for large `n`, when `ℓ₁ = n + c₁` and
`ν ≤ ℓ₁ + c₂ log₂ n + c₂`. -/
theorem eventually_succ_mul_factorial_le (c₁ c₂ : ℕ) {ℓ₁ ν : ℕ → ℕ}
    (h1 : ∀ᶠ n in atTop, ℓ₁ n = n + c₁)
    (h2 : ∀ᶠ n in atTop, ν n ≤ ℓ₁ n + (c₂ * Nat.log 2 n + c₂)) :
    ∀ᶠ n in atTop, (ν n + 1) * (ν n + 1).factorial ≤ ℓ₁ n ^ ℓ₁ n := by
  filter_upwards [h1, h2, eventually_mul_Lg_sq_le (2 * c₂ + 5),
    eventually_ge_atTop (2 * (c₁ + c₂) + 6)] with n e1 e2 e3 e4
  have hLg := one_le_Lg n
  have hlog : Nat.log 2 n + 1 ≤ Lg n := by
    unfold Lg; exact Nat.succ_le_succ (Nat.log_mono_right (Nat.le_add_right n 2))
  have hlogn : Nat.log 2 n ≤ n := (Nat.log_lt_self 2 (by omega)).le
  set a := n + c₁ with ha
  set d := c₂ * Nat.log 2 n + c₂ + 1 with hd'
  have hd : d + 1 ≤ (c₂ + 2) * Lg n := by
    have : c₂ * Nat.log 2 n + c₂ ≤ c₂ * Lg n := by
      calc c₂ * Nat.log 2 n + c₂ = c₂ * (Nat.log 2 n + 1) := by ring
        _ ≤ c₂ * Lg n := Nat.mul_le_mul_left c₂ hlog
    calc d + 1 = c₂ * Nat.log 2 n + c₂ + 2 := by omega
      _ ≤ c₂ * Lg n + 2 := by omega
      _ ≤ c₂ * Lg n + 2 * Lg n := by omega
      _ = (c₂ + 2) * Lg n := by ring
  -- `a + d ≤ 2^{2 Lg n}`
  have had : a + d ≤ 2 ^ (2 * Lg n) := by
    have h22 : n + 2 < 2 ^ Lg n := lt_two_pow_Lg n
    have hsq : a + d ≤ (n + 2) * (n + 2) := by
      have : c₂ * Nat.log 2 n ≤ c₂ * n := Nat.mul_le_mul_left c₂ hlogn
      nlinarith
    calc a + d ≤ (n + 2) * (n + 2) := hsq
      _ ≤ 2 ^ Lg n * 2 ^ Lg n := Nat.mul_le_mul h22.le h22.le
      _ = 2 ^ (2 * Lg n) := by rw [← pow_add]; ring_nf
  have hνd : ν n + 1 ≤ a + d := by omega
  have hmono : (ν n + 1) * (ν n + 1).factorial ≤ (a + d) * (a + d).factorial :=
    Nat.mul_le_mul hνd (Nat.factorial_le hνd)
  have hdesc : (a + d).factorial ≤ a.factorial * (a + d) ^ d := by
    have hf := Nat.factorial_mul_descFactorial (show d ≤ a + d by omega)
    rw [Nat.add_sub_cancel] at hf
    rw [← hf]
    exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
  have hfa := two_pow_mul_factorial_le a
  have hpow : (a + d) ^ (d + 1) ≤ 2 ^ (2 * Lg n * (d + 1)) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left had _
  have hexp : 2 * Lg n * (d + 1) + 1 ≤ a := by
    have hm : 2 * Lg n * (d + 1) ≤ 2 * Lg n * ((c₂ + 2) * Lg n) := Nat.mul_le_mul_left _ hd
    have hL2 : 1 ≤ Lg n ^ 2 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have key : 2 ^ a * ((a + d) * (a + d).factorial) ≤ 2 ^ a * a ^ a := by
    calc 2 ^ a * ((a + d) * (a + d).factorial)
        ≤ 2 ^ a * ((a + d) * (a.factorial * (a + d) ^ d)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hdesc)
      _ = (2 ^ a * a.factorial) * (a + d) ^ (d + 1) := by ring
      _ ≤ (2 * a ^ a) * 2 ^ (2 * Lg n * (d + 1)) := Nat.mul_le_mul hfa hpow
      _ = a ^ a * 2 ^ (2 * Lg n * (d + 1) + 1) := by ring
      _ ≤ a ^ a * 2 ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hexp)
      _ = 2 ^ a * a ^ a := by ring
  have hfin := Nat.le_of_mul_le_mul_left key (by positivity)
  rw [e1]
  exact le_trans hmono hfin

/-! ### Bit lengths -/

theorem ilen_le_of_abs_le {x : ℤ} {B : ℕ} (h : |x| ≤ (B : ℤ)) : ilen x ≤ Nat.log 2 B + 2 := by
  unfold ilen
  have hx : x.natAbs ≤ B := by
    have : ((x.natAbs : ℕ) : ℤ) ≤ (B : ℤ) := by rw [Int.natCast_natAbs]; exact h
    exact_mod_cast this
  exact Nat.add_le_add_right (Nat.log_mono_right hx) 2

theorem log_factorial_le (S : ℕ) : Nat.log 2 S.factorial ≤ S * S := by
  rcases Nat.eq_zero_or_pos S with h0 | hS
  · subst h0; simp
  · have h1 : S.factorial ≤ S ^ S := Nat.factorial_le_pow S
    have h2 : S ^ S < 2 ^ (S * S) := by
      rw [pow_mul]; exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)
    exact (Nat.log_lt_of_lt_pow (Nat.factorial_ne_zero S) (lt_of_le_of_lt h1 h2)).le

theorem ilen_le_of_abs_le_factorial {x : ℤ} {S : ℕ} (h : |x| ≤ (S.factorial : ℤ)) :
    ilen x ≤ S * S + 2 :=
  le_trans (ilen_le_of_abs_le h) (Nat.add_le_add_right (log_factorial_le S) 2)

theorem Desc.jmax_le {h : ℕ} (D : Desc h) {L : ℕ} (h0 : ilen D.j₀ ≤ L)
    (ht : ∀ t, ilen (D.j t) ≤ L) : D.jmax ≤ L := by
  unfold Desc.jmax
  exact max_le h0 (Finset.sup_le fun t _ => ht t)

theorem Desc.len_le {h : ℕ} (D : Desc h) {Lj Lw : ℕ} (h0 : ilen D.j₀ ≤ Lj)
    (ht : ∀ t, ilen (D.j t) ≤ Lj)
    (hw : ∀ t, ilen (D.g t).θ ≤ Lw ∧ ∀ i, ilen ((D.g t).w i) ≤ Lw) :
    D.len ≤ Lj + D.s * (Lj + Lw + h * Lw) := by
  unfold Desc.len
  have hsum : ∑ t, (ilen (D.j t) + ilen (D.g t).θ + ∑ i, ilen ((D.g t).w i)) ≤
      ∑ _t : Fin D.s, (Lj + Lw + h * Lw) := by
    refine Finset.sum_le_sum fun t _ => ?_
    have h1 : ∑ i, ilen ((D.g t).w i) ≤ ∑ _i : Fin h, Lw :=
      Finset.sum_le_sum fun i _ => (hw t).2 i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    have h2 := ht t
    have h3 := (hw t).1
    omega
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

/-! ### Sums of bounded terms -/

theorem sum_le_card_mul {ι : Type*} [Fintype ι] (f : ι → ℝ) (X : ℝ) (h : ∀ i, f i ≤ X) :
    ∑ i, f i ≤ (Fintype.card ι : ℝ) * X := by
  have := Finset.sum_le_card_nsmul Finset.univ f X (fun i _ => h i)
  simpa [nsmul_eq_mul] using this

end EpRigidity.ENP
