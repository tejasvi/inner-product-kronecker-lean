import EpRigidity.Proofs.M.OSL
import EpRigidity.Statements.S3Mw

/-!
# The covering reduction for general gates, with prime-power and digit covers

The proof of Theorem M uses the gates only through the block structure of their products: a
family of gates is `GateYoung g D c` if every product of at most `D` of them depends on `x` only
through the count vector of `x` on a labeling with at most `c` blocks (and arbitrarily on `y`).

* `poly_young`: a multilinear polynomial of degree `≤ D` in the gate values is, for each `y`, a Young
  sum over its monomials.
* `pp_cover` (Corollary 3.11): `[p^e ∤ ∑ a_j g_j]` is such a Young sum when `p^e − 1 ≤ D`.
* `digit_cover` (Proposition 3.27): the `t`-th base-`p` digit of `∑ ā_j g_j` (`ā_j = a_j mod p^e`),
  reduced mod `p`, is such a Young sum when `p^t ≤ D` (Lucas's theorem and Vandermonde's identity).
* `reduction_core`: covers that vanish on a level set of `⟨x, y⟩ mod q`, have families of size at
  most `e^{εk}` with `2ε ≤ 1/(10⁴c²)`, satisfy the one-sided lemma and jointly cover the set where
  the top sum is nonzero mod `m` cannot exist once `10⁴c² ln(6c² |R| 4^{q−1}) < k` (Lemma 3.16, the
  count of non-generic pairs and the density of the level sets).
* `circuit_bound`: for a circuit `[∑ a_j g_j mod m ∈ A]` computing `IP_q` or `¬IP_q` with gates
  satisfying `GateYoung g D c`, where `D ≥ D(m)` (prime-power covers) or `D ≥ D'(m)` (digit covers),
  `s + 1 ≥ e^{εk/D}`.
-/

open Finset MvPolynomial

namespace EpRigidity

namespace MwCover

open ThmM

variable {k s : ℕ}

/-- Products of at most `D` gates are pieces with at most `c` blocks. -/
def GateYoung (g : Fin s → BVec k → BVec k → Prop) (D c : ℕ) : Prop :=
  ∀ S : Finset (Fin s), S.card ≤ D → ∃ (lab : Fin k → Fin c) (Φ : (Fin c → ℕ) → BVec k → Prop),
    ∀ x y : BVec k, (∀ j ∈ S, g j x y) ↔ Φ (ct lab (supp x)) y

open Classical in
/-- The gate values as a `0/1` vector. -/
noncomputable def zvec (g : Fin s → BVec k → BVec k → Prop) (x y : BVec k) : Fin s → Fin 2 :=
  fun j => if g j x y then 1 else 0

open Classical in
/-- A multilinear polynomial of degree `≤ D` in the gate values is a Young sum. -/
theorem poly_young {p : ℕ} [Fact p.Prime] (g : Fin s → BVec k → BVec k → Prop) {D c : ℕ} (hc : 1 ≤ c)
    (hY : GateYoung g D c) (P : MvPolynomial (Fin s) (ZMod p))
    (hml : ∀ μ ∈ P.support, ∀ j, μ j ≤ 1) (hdeg : P.totalDegree ≤ D) :
    ∃ (lab : (Fin s →₀ ℕ) → Fin k → Fin c) (φ : BVec k → (Fin s →₀ ℕ) → (Fin c → ℕ) → ZMod p),
      ∀ x y : BVec k, youngSum P.support lab (φ y) (supp x) = eval (pt01 (zvec g x y)) P := by
  have hsupp : ∀ μ ∈ P.support, μ.support.card ≤ D := by
    intro μ hμ
    calc μ.support.card = ∑ j ∈ μ.support, 1 := by simp
      _ ≤ ∑ j ∈ μ.support, μ j := Finset.sum_le_sum fun j hj =>
          Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
      _ = μ.sum (fun _ e => e) := rfl
      _ ≤ P.totalDegree := le_totalDegree hμ
      _ ≤ D := hdeg
  have hY' : ∀ μ : Fin s →₀ ℕ, ∃ (lab : Fin k → Fin c) (Φ : (Fin c → ℕ) → BVec k → Prop),
      μ ∈ P.support → ∀ x y : BVec k, (∀ j ∈ μ.support, g j x y) ↔ Φ (ct lab (supp x)) y := by
    intro μ
    by_cases hμ : μ ∈ P.support
    · obtain ⟨lab, Φ, h⟩ := hY μ.support (hsupp μ hμ)
      exact ⟨lab, Φ, fun _ => h⟩
    · exact ⟨fun _ => ⟨0, by omega⟩, fun _ _ => True, fun h => absurd h hμ⟩
  choose lab Φ hΦ using hY'
  refine ⟨lab, fun y μ cv => P.coeff μ * (if Φ μ cv y then 1 else 0), fun x y => ?_⟩
  rw [show pt01 (zvec g x y) = fun j => ((zvec g x y j : ℕ) : ZMod p) from rfl,
    eval_multilinear P hml (zvec g x y)]
  unfold youngSum
  refine Finset.sum_congr rfl fun μ hμ => ?_
  show P.coeff μ * (if Φ μ (ct (lab μ) (supp x)) y then 1 else 0) =
    P.coeff μ * (if ∀ i ∈ μ.support, zvec g x y i = 1 then 1 else 0)
  congr 1
  have hiff : (∀ i ∈ μ.support, zvec g x y i = 1) ↔ Φ μ (ct (lab μ) (supp x)) y := by
    rw [← hΦ μ hμ x y]
    refine forall₂_congr fun i _ => ?_
    simp only [zvec]
    split_ifs with h <;> simp [h]
  by_cases h : Φ μ (ct (lab μ) (supp x)) y
  · rw [if_pos h, if_pos (hiff.mpr h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mp h'))]

open Classical in
theorem sum_zvec (g : Fin s → BVec k → BVec k → Prop) (a : Fin s → ℤ) (x y : BVec k) :
    (∑ j, a j * (((zvec g x y j : ℕ) : ℤ))) = ∑ j, a j * (if g j x y then (1 : ℤ) else 0) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : g j x y <;> simp [zvec, h]

/-- `p^e ∣ ∑ a_j z_j ↔ p^e ∣ ∑ ā_j z_j` with `ā_j = a_j mod p^e`. -/
theorem dvd_iff_abar (p e : ℕ) (hp : 0 < p) (a : Fin s → ℤ) (z : Fin s → ℕ) :
    ((p ^ e : ℕ) : ℤ) ∣ ∑ j, a j * (z j : ℤ) ↔
      p ^ e ∣ ∑ j, (a j % ((p ^ e : ℕ) : ℤ)).toNat * z j := by
  have hP0 : (0 : ℤ) < (p : ℤ) ^ e := pow_pos (by exact_mod_cast hp) e
  rw [← Int.natCast_dvd_natCast]
  push_cast
  have hab : ∀ j, (((a j % (p : ℤ) ^ e).toNat : ℕ) : ℤ) = a j % (p : ℤ) ^ e :=
    fun j => Int.toNat_of_nonneg (Int.emod_nonneg _ hP0.ne')
  simp only [hab]
  have hdiff : (∑ j, a j * (z j : ℤ)) - ∑ j, a j % (p : ℤ) ^ e * (z j : ℤ) =
      (p : ℤ) ^ e * ∑ j, a j / (p : ℤ) ^ e * (z j : ℤ) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := Int.emod_add_ediv_mul (a j) ((p : ℤ) ^ e)
    linear_combination (-(z j : ℤ)) * this
  constructor
  · intro h
    have := dvd_sub h (Dvd.intro _ hdiff.symm)
    simpa using this
  · intro h
    have := dvd_add h (Dvd.intro _ hdiff.symm)
    simpa using this

open Classical in
/-- **Corollary 3.11** for general gates: `[p^e ∤ ∑ a_j g_j]` is a Young sum. -/
theorem pp_cover {m p : ℕ} (hp : p ∈ m.primeFactors) (a : Fin s → ℤ)
    (g : Fin s → BVec k → BVec k → Prop) {D c : ℕ} (hc : 1 ≤ c) (hY : GateYoung g D c)
    (hD : p ^ m.factorization p - 1 ≤ D) :
    ∃ (𝒥 : Finset (Fin s →₀ ℕ)) (lab : (Fin s →₀ ℕ) → Fin k → Fin c)
      (φ : BVec k → (Fin s →₀ ℕ) → (Fin c → ℕ) → ZMod p),
      𝒥.card ≤ (s + 1) ^ D ∧ ∀ x y : BVec k, youngSum 𝒥 lab (φ y) (supp x) =
        if ((p ^ m.factorization p : ℕ) : ℤ) ∣ ∑ j, a j * (if g j x y then (1 : ℤ) else 0)
        then 0 else 1 := by
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  obtain ⟨P, hPd, hml, hcard, hev⟩ := pp_poly (p := p) (m.factorization p) a
  obtain ⟨lab, φ, hφ⟩ := poly_young g hc hY P hml (hPd.trans hD)
  refine ⟨P.support, lab, φ, hcard.trans (Nat.pow_le_pow_right (by omega) hD), fun x y => ?_⟩
  rw [hφ, hev, sum_zvec]

/-- The digit polynomial: `g ↦ ⌊∑ ā_j g_j / p^t⌋ mod p` is multilinear of degree `≤ p^t`. -/
theorem digit_poly {p : ℕ} [hp : Fact p.Prime] (abar : Fin s → ℕ) (t : ℕ) :
    ∃ P : MvPolynomial (Fin s) (ZMod p), P.totalDegree ≤ p ^ t ∧
      (∀ μ ∈ P.support, ∀ j, μ j ≤ 1) ∧ P.support.card ≤ (s + 1) ^ (p ^ t) ∧
      ∀ g : Fin s → Fin 2, eval (pt01 g) P = (((∑ j, abar j * (g j : ℕ)) / p ^ t : ℕ) : ZMod p) := by
  obtain ⟨Q, hQd, hQe⟩ := binom_poly (p := p) abar univ (p ^ t)
  obtain ⟨P, hPd, hml, hcard, hev⟩ := multilinearize Q hQd
  refine ⟨P, hPd, hml, hcard, fun g => ?_⟩
  have h1 := hev g
  rw [show (fun j => ((g j : ℕ) : ZMod p)) = pt01 g from rfl, hQe g] at h1
  rw [h1]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (lucas_pow _ t)

open Classical in
/-- **Proposition 3.27**, the covers: the `t`-th digit of `∑ ā_j g_j` mod `p` is a Young sum. -/
theorem digit_cover {p : ℕ} [Fact p.Prime] (abar : Fin s → ℕ) (t : ℕ)
    (g : Fin s → BVec k → BVec k → Prop) {D c : ℕ} (hc : 1 ≤ c) (hY : GateYoung g D c)
    (ht : p ^ t ≤ D) :
    ∃ (𝒥 : Finset (Fin s →₀ ℕ)) (lab : (Fin s →₀ ℕ) → Fin k → Fin c)
      (φ : BVec k → (Fin s →₀ ℕ) → (Fin c → ℕ) → ZMod p),
      𝒥.card ≤ (s + 1) ^ D ∧ ∀ x y : BVec k, youngSum 𝒥 lab (φ y) (supp x) =
        (((∑ j, abar j * (zvec g x y j : ℕ)) / p ^ t : ℕ) : ZMod p) := by
  obtain ⟨P, hPd, hml, hcard, hev⟩ := digit_poly (p := p) abar t
  obtain ⟨lab, φ, hφ⟩ := poly_young g hc hY P hml (hPd.trans ht)
  refine ⟨P.support, lab, φ, hcard.trans (Nat.pow_le_pow_right (by omega) ht), fun x y => ?_⟩
  rw [hφ, hev]

/-! ## The reduction -/

open Classical in
/-- **The covering reduction** (proof of Theorem 3.3 from the one-sided lemma, abstracted). -/
theorem reduction_core {q c : ℕ} (hq : 2 ≤ q) (hc : 1 ≤ c) (hkq : q - 1 ≤ k)
    {ι ρ : Type} (R : Finset ρ) (pr : ρ → ℕ) (𝒥 : ρ → Finset ι) (lab : ρ → ι → Fin k → Fin c)
    (φ : ∀ r, BVec k → ι → (Fin c → ℕ) → ZMod (pr r)) (Z : BVec k → BVec k → Prop)
    (hZ : (∀ x y, Z x y ↔ ip x y % q = 0) ∨ (∀ x y, Z x y ↔ ip x y % q ≠ 0))
    (hcov : ∀ x y, Z x y → ∃ r ∈ R, youngSum (𝒥 r) (lab r) (φ r y) (supp x) ≠ 0)
    (r₀ : ℕ)
    (hvan : ∀ x y, ip x y % q = r₀ % q → ∀ r ∈ R, youngSum (𝒥 r) (lab r) (φ r y) (supp x) = 0)
    (ε : ℝ) (hε : 2 * ε ≤ 1 / (10 ^ 4 * (c : ℝ) ^ 2))
    (hcard : ∀ r ∈ R, ((𝒥 r).card : ℝ) ≤ Real.exp (ε * k))
    (hosl : ∀ r ∈ R, ∀ (Y : Finset (Fin k)) (ψ : ι → (Fin c → ℕ) → ZMod (pr r)),
      (∀ u : Finset (Fin k), (u ∩ Y).card % q = r₀ % q → youngSum (𝒥 r) (lab r) ψ u = 0) →
      ∀ x : Finset (Fin k), Generic (𝒥 r) (lab r) Y x → youngSum (𝒥 r) (lab r) ψ x = 0)
    (hk : 10 ^ 4 * (c : ℝ) ^ 2 * Real.log (6 * (c : ℝ) ^ 2 * R.card * 4 ^ (q - 1)) < k) :
    False := by
  have hcpos : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  set E : ℝ := Real.exp (-(k / (10 ^ 4 * (c : ℝ) ^ 2))) with hEdef
  -- each cover is rarely nonzero
  have hrare : ∀ r ∈ R, ((univ.filter fun xy : BVec k × BVec k =>
      youngSum (𝒥 r) (lab r) (φ r xy.2) (supp xy.1) ≠ 0).card : ℝ) ≤
      6 * (c : ℝ) ^ 2 * E * 4 ^ k := by
    intro r hr
    have h2 := two_sided q (pr r) c k (𝒥 r) (lab r) (φ r) r₀
      (fun Y ψ hY x hx => hosl r hr Y ψ hY x hx) (fun x y hxy => hvan x y hxy r hr)
    have h3 := card_not_generic k c (by omega) (𝒥 r) (lab r)
    have h4 : ((c : ℝ) * (𝒥 r).card) ^ 2 ≤ (c : ℝ) ^ 2 * Real.exp (2 * ε * k) := by
      rw [mul_pow, show 2 * ε * k = ε * k + ε * k by ring, Real.exp_add]
      have h0 : (0 : ℝ) ≤ (𝒥 r).card := Nat.cast_nonneg _
      have h1 := hcard r hr
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have h5 : Real.exp (2 * ε * k) * Real.exp (-(k / (5000 * (c : ℝ) ^ 2))) ≤ E := by
      rw [← Real.exp_add, hEdef, Real.exp_le_exp]
      have hk0' : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have : 2 * ε * k ≤ k / (10 ^ 4 * (c : ℝ) ^ 2) := by
        rw [div_eq_mul_one_div]
        nlinarith
      have e2 : (k : ℝ) / (5000 * (c : ℝ) ^ 2) = 2 * (k / (10 ^ 4 * (c : ℝ) ^ 2)) := by
        field_simp
        ring
      linarith
    calc ((univ.filter fun xy : BVec k × BVec k =>
          youngSum (𝒥 r) (lab r) (φ r xy.2) (supp xy.1) ≠ 0).card : ℝ)
        ≤ ((univ.filter fun YX : Finset (Fin k) × Finset (Fin k) =>
          ¬ Generic (𝒥 r) (lab r) YX.1 YX.2).card : ℝ) := by exact_mod_cast h2
      _ ≤ 6 * ((c : ℝ) * (𝒥 r).card) ^ 2 * Real.exp (-(k / (5000 * c ^ 2))) * 4 ^ k := h3
      _ ≤ 6 * ((c : ℝ) ^ 2 * Real.exp (2 * ε * k)) * Real.exp (-(k / (5000 * c ^ 2))) * 4 ^ k := by
          gcongr
      _ = 6 * (c : ℝ) ^ 2 * (Real.exp (2 * ε * k) * Real.exp (-(k / (5000 * c ^ 2)))) * 4 ^ k := by
          ring
      _ ≤ 6 * (c : ℝ) ^ 2 * E * 4 ^ k := by gcongr
  -- the covering
  have hcover : (univ.filter fun xy : BVec k × BVec k => Z xy.1 xy.2) ⊆
      R.biUnion fun r => univ.filter fun xy : BVec k × BVec k =>
        youngSum (𝒥 r) (lab r) (φ r xy.2) (supp xy.1) ≠ 0 := by
    intro xy hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy
    obtain ⟨r, hr, hne⟩ := hcov xy.1 xy.2 hxy
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨r, hr, hne⟩
  have hupper : ((univ.filter fun xy : BVec k × BVec k => Z xy.1 xy.2).card : ℝ) ≤
      R.card * (6 * (c : ℝ) ^ 2 * E * 4 ^ k) := by
    calc ((univ.filter fun xy : BVec k × BVec k => Z xy.1 xy.2).card : ℝ)
        ≤ ∑ r ∈ R, ((univ.filter fun xy : BVec k × BVec k =>
          youngSum (𝒥 r) (lab r) (φ r xy.2) (supp xy.1) ≠ 0).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ R, 6 * (c : ℝ) ^ 2 * E * 4 ^ k := Finset.sum_le_sum hrare
      _ = R.card * (6 * (c : ℝ) ^ 2 * E * 4 ^ k) := by rw [Finset.sum_const, nsmul_eq_mul]
  -- the density of the level set
  have hlower : (4 : ℝ) ^ k ≤
      ((univ.filter fun xy : BVec k × BVec k => Z xy.1 xy.2).card : ℝ) * 4 ^ (q - 1) := by
    have h4 : (4 : ℕ) ≤ 4 ^ (q - 1) := by
      calc (4 : ℕ) = 4 ^ 1 := by norm_num
        _ ≤ 4 ^ (q - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rcases hZ with hZ | hZ
    · have heq : (univ.filter fun xy : BVec k × BVec k => Z xy.1 xy.2) =
          univ.filter fun xy : BVec k × BVec k => ip xy.1 xy.2 % q = 0 := by
        ext xy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hZ xy.1 xy.2
      rw [heq, card_ip_filter k q (fun n => n % q = 0)]
      exact_mod_cast density_zero k q hq hkq
    · have heq : (univ.filter fun xy : BVec k × BVec k => Z xy.1 xy.2) =
          univ.filter fun xy : BVec k × BVec k => ip xy.1 xy.2 % q ≠ 0 := by
        ext xy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hZ xy.1 xy.2
      rw [heq, card_ip_filter k q (fun n => n % q ≠ 0)]
      have hk1 : 1 ≤ k := by omega
      have := density_ne_zero k q hq hk1
      have h' := Nat.mul_le_mul_left
        (univ.filter fun XY : Finset (Fin k) × Finset (Fin k) => (XY.1 ∩ XY.2).card % q ≠ 0).card h4
      exact_mod_cast this.trans h'
  -- contradiction
  set A : ℝ := 6 * (c : ℝ) ^ 2 * R.card * 4 ^ (q - 1) with hAdef
  have hcomb : (1 : ℝ) ≤ A * E := by
    have h4k : (0 : ℝ) < 4 ^ k := by positivity
    have := hlower.trans (mul_le_mul_of_nonneg_right hupper (by positivity))
    rw [hAdef]
    nlinarith
  have hApos : 0 < A := by
    rcases lt_or_ge 0 A with h | h
    · exact h
    · have hE0 : 0 < E := Real.exp_pos _
      nlinarith
  have hAE : A * E < 1 := by
    rw [hEdef, ← Real.exp_log hApos, ← Real.exp_add]
    have hpos : (0 : ℝ) < 10 ^ 4 * (c : ℝ) ^ 2 := by positivity
    have : Real.log A < k / (10 ^ 4 * (c : ℝ) ^ 2) := by
      rw [lt_div_iff₀ hpos]
      linarith
    calc Real.exp (Real.log A + -(k / (10 ^ 4 * (c : ℝ) ^ 2))) < Real.exp 0 :=
          Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  linarith

theorem card_primeFactors_le_m (m : ℕ) : m.primeFactors.card ≤ m - 1 := by
  have hsub : m.primeFactors ⊆ Finset.Icc 2 m := by
    intro p hp
    rw [Finset.mem_Icc]
    exact ⟨(Nat.prime_of_mem_primeFactors hp).two_le, Nat.le_of_mem_primeFactors hp⟩
  have := card_le_card hsub
  rw [Nat.card_Icc] at this
  omega

open Classical in
/-- The top sum of a circuit, its level sets, and the residue class on which it vanishes. -/
theorem top_cases {q m k s : ℕ} (hq : 2 ≤ q) (g : Fin s → BVec k → BVec k → Prop)
    (a : Fin s → ℤ) (A : Set (ZMod m)) (hA : A = {0} ∨ A = {0}ᶜ)
    (hcomp : (∀ x y, modTop m A a (fun j => g j x y) ↔ IPq q x y) ∨
      (∀ x y, modTop m A a (fun j => g j x y) ↔ ¬ IPq q x y)) :
    ∃ r : ℕ, (∀ x y, ip x y % q = r % q →
        (m : ℤ) ∣ ∑ j, a j * (if g j x y then (1 : ℤ) else 0)) ∧
      ((∀ x y, ¬ (m : ℤ) ∣ ∑ j, a j * (if g j x y then (1 : ℤ) else 0) ↔ ip x y % q = 0) ∨
        (∀ x y, ¬ (m : ℤ) ∣ ∑ j, a j * (if g j x y then (1 : ℤ) else 0) ↔ ip x y % q ≠ 0)) := by
  set L : BVec k → BVec k → ℤ := fun x y => ∑ j, a j * (if g j x y then (1 : ℤ) else 0)
    with hLdef
  have hmod : ∀ x y, modTop m A a (fun j => g j x y) ↔ ((L x y : ℤ) : ZMod m) ∈ A := by
    intro x y
    unfold modTop
    simp only [hLdef]
    push_cast
    rfl
  have hcast : ∀ x y, ((L x y : ℤ) : ZMod m) = 0 ↔ (m : ℤ) ∣ L x y := fun x y =>
    ZMod.intCast_zmod_eq_zero_iff_dvd _ _
  have h1q : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
  show ∃ r : ℕ, (∀ x y, ip x y % q = r % q → (m : ℤ) ∣ L x y) ∧
    ((∀ x y, ¬ (m : ℤ) ∣ L x y ↔ ip x y % q = 0) ∨ (∀ x y, ¬ (m : ℤ) ∣ L x y ↔ ip x y % q ≠ 0))
  rcases hA with hA0 | hA0 <;> rcases hcomp with hf | hf
  · have e : ∀ x y, (m : ℤ) ∣ L x y ↔ ip x y % q = 0 := fun x y => by
      rw [← hcast, ← Set.mem_singleton_iff, ← hA0, ← hmod, hf]
      rfl
    refine ⟨0, fun x y h => (e x y).mpr (by simpa using h), Or.inr fun x y => ?_⟩
    rw [e]
  · have e : ∀ x y, (m : ℤ) ∣ L x y ↔ ip x y % q ≠ 0 := fun x y => by
      rw [← hcast, ← Set.mem_singleton_iff, ← hA0, ← hmod, hf]
      rfl
    refine ⟨1, fun x y h => (e x y).mpr (by rw [h, h1q]; exact one_ne_zero), Or.inl fun x y => ?_⟩
    rw [e, not_not]
  · have e : ∀ x y, ¬ (m : ℤ) ∣ L x y ↔ ip x y % q = 0 := fun x y => by
      rw [← hcast, ← Set.mem_singleton_iff, ← Set.mem_compl_iff, ← hA0, ← hmod, hf]
      rfl
    refine ⟨1, fun x y h => ?_, Or.inl e⟩
    by_contra hn
    have := (e x y).mp hn
    rw [h, h1q] at this
    exact one_ne_zero this
  · have e : ∀ x y, ¬ (m : ℤ) ∣ L x y ↔ ip x y % q ≠ 0 := fun x y => by
      rw [← hcast, ← Set.mem_singleton_iff, ← Set.mem_compl_iff, ← hA0, ← hmod, hf]
      rfl
    refine ⟨0, fun x y h => ?_, Or.inr e⟩
    by_contra hn
    exact (e x y).mp hn (by simpa using h)

open Classical in
/-- **The lower bound from the covers**, for gates whose products are pieces with `≤ c` blocks:
with prime-power covers when `D ≥ D(m)`, with digit covers when `D ≥ D'(m)`. -/
theorem circuit_bound {q m c D k s : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) (hc : 1 ≤ c) (hD1 : 1 ≤ D)
    (useD' : Bool) (hD : (if useD' then Dpm m else Dm m) ≤ D)
    (g : Fin s → BVec k → BVec k → Prop) (hY : GateYoung g D c)
    (a : Fin s → ℤ) (A : Set (ZMod m)) (hA : A = {0} ∨ A = {0}ᶜ)
    (hcomp : (∀ x y, modTop m A a (fun j => g j x y) ↔ IPq q x y) ∨
      (∀ x y, modTop m A a (fun j => g j x y) ↔ ¬ IPq q x y))
    (ε : ℝ) (hε : 2 * ε ≤ 1 / (10 ^ 4 * (c : ℝ) ^ 2))
    (hosl : ∀ p ∈ m.primeFactors, ∀ (𝒥 : Finset (Fin s →₀ ℕ))
      (lab : (Fin s →₀ ℕ) → Fin k → Fin c) (ψ : (Fin s →₀ ℕ) → (Fin c → ℕ) → ZMod p),
      (𝒥.card : ℝ) ≤ Real.exp (ε * k) → ∀ (Y : Finset (Fin k)) (r : ℕ),
      (∀ u : Finset (Fin k), (u ∩ Y).card % q = r % q → youngSum 𝒥 lab ψ u = 0) →
      ∀ x : Finset (Fin k), Generic 𝒥 lab Y x → youngSum 𝒥 lab ψ x = 0)
    (hkq : q - 1 ≤ k)
    (hk : 10 ^ 4 * (c : ℝ) ^ 2 * Real.log (6 * (c : ℝ) ^ 2 * (m : ℝ) ^ 2 * 4 ^ (q - 1)) < k) :
    Real.exp (ε * k / D) ≤ (s : ℝ) + 1 := by
  by_contra hlt
  push Not at hlt
  have hsD : ((s : ℝ) + 1) ^ D ≤ Real.exp (ε * k) := by
    calc ((s : ℝ) + 1) ^ D ≤ (Real.exp (ε * k / D)) ^ D :=
          pow_le_pow_left₀ (by positivity) hlt.le D
      _ = Real.exp (ε * k) := by
          rw [← Real.exp_nat_mul]
          congr 1
          have : (D : ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
          field_simp
  have hcardD : ∀ n : ℕ, n ≤ (s + 1) ^ D → (n : ℝ) ≤ Real.exp (ε * k) := by
    intro n hn
    calc (n : ℝ) ≤ (((s + 1) ^ D : ℕ) : ℝ) := by exact_mod_cast hn
      _ = ((s : ℝ) + 1) ^ D := by push_cast; ring
      _ ≤ Real.exp (ε * k) := hsD
  obtain ⟨r, hr, hZ⟩ := top_cases hq g a A hA hcomp
  set L : BVec k → BVec k → ℤ := fun x y => ∑ j, a j * (if g j x y then (1 : ℤ) else 0)
    with hLdef
  have hpf : 1 ≤ m.primeFactors.card := by
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    exact Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩⟩
  have hpf' := card_primeFactors_le_m m
  have hlog : ∀ n : ℕ, 1 ≤ n → n ≤ m ^ 2 →
      10 ^ 4 * (c : ℝ) ^ 2 * Real.log (6 * (c : ℝ) ^ 2 * n * 4 ^ (q - 1)) < k := by
    intro n hn1 hn2
    refine lt_of_le_of_lt ?_ hk
    have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.log_le_log (by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      positivity)
    have : (n : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hn2
    gcongr
  cases useD' with
  | false =>
    simp only [Bool.false_eq_true, if_false] at hD
    have hcov : ∀ p : ℕ, ∃ (𝒥 : Finset (Fin s →₀ ℕ)) (lab : (Fin s →₀ ℕ) → Fin k → Fin c)
        (φ : BVec k → (Fin s →₀ ℕ) → (Fin c → ℕ) → ZMod p), p ∈ m.primeFactors →
        𝒥.card ≤ (s + 1) ^ D ∧ ∀ x y : BVec k, youngSum 𝒥 lab (φ y) (supp x) =
          if ((p ^ m.factorization p : ℕ) : ℤ) ∣ ∑ j, a j * (if g j x y then (1 : ℤ) else 0)
          then 0 else 1 := by
      intro p
      by_cases hp : p ∈ m.primeFactors
      · obtain ⟨𝒥, lab, φ, h1, h2⟩ := pp_cover hp a g hc hY ((primePow_le_Dm m p hp).trans hD)
        exact ⟨𝒥, lab, φ, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨∅, fun _ _ => ⟨0, by omega⟩, fun _ _ _ => 0, fun h => absurd h hp⟩
    choose 𝒥 lab φ hJ using hcov
    refine reduction_core hq hc hkq m.primeFactors (fun p => p) 𝒥 lab φ
      (fun x y => ¬ (m : ℤ) ∣ L x y) hZ ?_ r ?_ ε hε
      (fun p hp => hcardD _ (hJ p hp).1) ?_
      (hlog _ hpf (hpf'.trans ((Nat.sub_le m 1).trans (Nat.le_self_pow (by norm_num) m))))
    · intro x y hxy
      rw [int_dvd_iff_primePow m (by omega)] at hxy
      push Not at hxy
      obtain ⟨p, hp, hnd⟩ := hxy
      have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      refine ⟨p, hp, ?_⟩
      rw [(hJ p hp).2 x y, if_neg hnd]
      exact one_ne_zero
    · intro x y hxy p hp
      rw [(hJ p hp).2 x y, if_pos]
      exact (Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd m p)).trans (hr x y hxy)
    · intro p hp Y ψ hY x hx
      exact hosl p hp (𝒥 p) (lab p) ψ (hcardD _ (hJ p hp).1) Y r hY x hx
  | true =>
    simp only [if_true] at hD
    set R : Finset (Σ _ : ℕ, ℕ) := m.primeFactors.sigma fun p => range (m.factorization p)
      with hR
    set abar : ℕ → Fin s → ℕ := fun p j => (a j % ((p ^ m.factorization p : ℕ) : ℤ)).toNat
      with habar
    have hcov : ∀ rr : (Σ _ : ℕ, ℕ), ∃ (𝒥 : Finset (Fin s →₀ ℕ))
        (lab : (Fin s →₀ ℕ) → Fin k → Fin c)
        (φ : BVec k → (Fin s →₀ ℕ) → (Fin c → ℕ) → ZMod rr.1), rr ∈ R →
        𝒥.card ≤ (s + 1) ^ D ∧ ∀ x y : BVec k, youngSum 𝒥 lab (φ y) (supp x) =
          (((∑ j, abar rr.1 j * (zvec g x y j : ℕ)) / rr.1 ^ rr.2 : ℕ) : ZMod rr.1) := by
      intro rr
      by_cases hrr : rr ∈ R
      · obtain ⟨hp, ht⟩ := Finset.mem_sigma.mp hrr
        have : Fact rr.1.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
        have hpt : rr.1 ^ rr.2 ≤ D := by
          refine le_trans ?_ hD
          refine le_trans (Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos
            (show rr.2 ≤ m.factorization rr.1 - 1 by rw [mem_range] at ht; omega)) ?_
          exact Finset.le_sup (f := fun p => p ^ (m.factorization p - 1)) hp
        obtain ⟨𝒥, lab, φ, h1, h2⟩ := digit_cover (p := rr.1) (abar rr.1) rr.2 g hc hY hpt
        exact ⟨𝒥, lab, φ, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨∅, fun _ _ => ⟨0, by omega⟩, fun _ _ _ => 0, fun h => absurd h hrr⟩
    choose 𝒥 lab φ hJ using hcov
    have hRcard : R.card ≤ m ^ 2 := by
      rw [hR, card_sigma]
      calc ∑ p ∈ m.primeFactors, (range (m.factorization p)).card
          ≤ ∑ _p ∈ m.primeFactors, m := sum_le_sum fun p _ => by
            rw [card_range]
            exact (Nat.factorization_lt p (by omega)).le
        _ = m.primeFactors.card * m := by rw [sum_const, smul_eq_mul]
        _ ≤ m ^ 2 := by
            rw [sq]
            exact Nat.mul_le_mul_right _ (hpf'.trans (by omega))
    have hR1 : 1 ≤ R.card := by
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < m.primeFactors.card)
      have h1 : 1 ≤ m.factorization p :=
        ((Nat.prime_of_mem_primeFactors hp).dvd_iff_one_le_factorization (by omega)).mp
          (Nat.dvd_of_mem_primeFactors hp)
      exact Finset.card_pos.mpr ⟨⟨p, 0⟩, Finset.mem_sigma.mpr ⟨hp,
        mem_range.mpr (show 0 < m.factorization p by omega)⟩⟩
    -- the digits of the reduced sum
    have hL : ∀ x y, ∀ p ∈ m.primeFactors,
        (((p ^ m.factorization p : ℕ) : ℤ) ∣ L x y ↔
          p ^ m.factorization p ∣ ∑ j, abar p j * (zvec g x y j : ℕ)) := by
      intro x y p hp
      have := dvd_iff_abar p (m.factorization p) (Nat.prime_of_mem_primeFactors hp).pos a
        (fun j => (zvec g x y j : ℕ))
      rw [← this, hLdef]
      simp only
      rw [← sum_zvec g a x y]
    refine reduction_core hq hc hkq R (fun rr => rr.1) 𝒥 lab φ
      (fun x y => ¬ (m : ℤ) ∣ L x y) hZ ?_ r ?_ ε hε
      (fun rr hrr => hcardD _ (hJ rr hrr).1) ?_ (hlog _ hR1 hRcard)
    · intro x y hxy
      rw [int_dvd_iff_primePow m (by omega)] at hxy
      push Not at hxy
      obtain ⟨p, hp, hnd⟩ := hxy
      have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      rw [hL x y p hp, pow_dvd_iff_digits] at hnd
      push Not at hnd
      obtain ⟨t, ht, hnt⟩ := hnd
      have hmem : (⟨p, t⟩ : Σ _ : ℕ, ℕ) ∈ R := Finset.mem_sigma.mpr ⟨hp, mem_range.mpr ht⟩
      refine ⟨⟨p, t⟩, hmem, ?_⟩
      rw [(hJ ⟨p, t⟩ hmem).2 x y]
      intro h0
      exact hnt ((ZMod.natCast_eq_zero_iff _ _).mp h0)
    · intro x y hxy rr hrr
      obtain ⟨hp, ht⟩ := Finset.mem_sigma.mp hrr
      have : Fact rr.1.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      rw [(hJ rr hrr).2 x y]
      have hdvd : ((rr.1 ^ m.factorization rr.1 : ℕ) : ℤ) ∣ L x y :=
        (Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd m rr.1)).trans (hr x y hxy)
      rw [hL x y rr.1 hp, pow_dvd_iff_digits] at hdvd
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (hdvd rr.2 (mem_range.mp ht))
    · intro rr hrr Y ψ hY x hx
      obtain ⟨hp, -⟩ := Finset.mem_sigma.mp hrr
      exact hosl rr.1 hp (𝒥 rr) (lab rr) ψ (hcardD _ (hJ rr hrr).1) Y r hY x hx

end MwCover

end EpRigidity
