import Mathlib

/-!
# A Jacobian criterion for polynomial maps

Let `𝕜` be an algebraically closed field (the proof uses that it is perfect) and
`Φ : ι → MvPolynomial κ 𝕜` a polynomial map, with `ι` and `κ` finite. If the Jacobian matrix
`(∂Φ_i/∂t_x)` has full row rank at one point `t₀`, i.e. its columns
`(eval t₀ (pderiv x (Φ i)))_i` span `ι → 𝕜`, then `bind₁ Φ` (the substitution `f ↦ f(Φ)`) is
injective: `f(Φ) = 0` as a polynomial only for `f = 0`. (Together with
`eq_zero_of_eval_torus`, this gives the pointwise form used in `EpRigidity.K2Dense.Dense`: no
nonzero polynomial vanishes on the image of the torus under `Φ`.)

The proof is the classical minimal-degree argument. If `f(Φ) = 0`, the chain rule gives
`Σ_i (∂_i f)(Φ) · ∂_x Φ_i = 0` for every variable `x`, and full rank of the Jacobian at one point
(an adjugate argument over the domain `MvPolynomial κ 𝕜`) gives `(∂_i f)(Φ) = 0` for every `i`.
By induction on the total degree, every `∂_i f` vanishes. In characteristic zero this makes `f`
constant; in characteristic `p` it makes `f = g^p` with `g` of smaller degree (perfectness), and
`g(Φ)^p = f(Φ) = 0` gives `g(Φ) = 0`.

Main results:
* `EpRigidity.K2Dense.pderiv_bind₁`: the chain rule for `pderiv` and `bind₁`.
* `EpRigidity.K2Dense.eq_zero_of_bind₁_eq_zero`: the Jacobian criterion.
* `EpRigidity.K2Dense.eq_zero_of_eval_torus`: a polynomial vanishing on the torus `(𝕜ˣ)^κ` is zero.
-/

open MvPolynomial

namespace EpRigidity.K2Dense

section Chain

variable {R : Type*} [CommRing R] {ι κ : Type*} [Fintype ι]

/-- The chain rule for `pderiv` and `bind₁`. -/
theorem pderiv_bind₁ (Φ : ι → MvPolynomial κ R) (x : κ) (f : MvPolynomial ι R) :
    pderiv x (bind₁ Φ f) = ∑ i, bind₁ Φ (pderiv i f) * pderiv x (Φ i) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i h =>
    rw [map_mul, bind₁_X_right, pderiv_mul, h, Finset.sum_mul]
    simp only [pderiv_mul, pderiv_X, map_add, map_mul, bind₁_X_right, add_mul,
      Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Ne.symm hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi

end Chain

section Degree

variable {R : Type*} [CommRing R] {ι : Type*}

/-- The total degree drops under a partial derivative. -/
theorem totalDegree_pderiv_lt (i : ι) (f : MvPolynomial ι R) (hf : 0 < f.totalDegree) :
    (pderiv i f).totalDegree < f.totalDegree := by
  classical
  have key : ∀ m ∈ (pderiv i f).support, (m.sum fun _ e => e) + 1 ≤ f.totalDegree := by
    intro m hm
    have hc : (pderiv i f).coeff m ≠ 0 := mem_support_iff.mp hm
    rw [coeff_pderiv] at hc
    have hs : m + Finsupp.single i 1 ∈ f.support :=
      mem_support_iff.mpr (left_ne_zero_of_mul hc)
    have h1 := le_totalDegree hs
    rwa [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl] at h1
  have : (pderiv i f).totalDegree ≤ f.totalDegree - 1 := by
    apply Finset.sup_le
    intro m hm
    have := key m hm
    omega
  omega

end Degree

section Field

variable {𝕜 : Type*} [Field 𝕜]

/-- In characteristic zero, a polynomial all of whose partial derivatives vanish is constant. -/
theorem eq_C_of_pderiv_eq_zero [CharZero 𝕜] {ι : Type*} (f : MvPolynomial ι 𝕜)
    (h : ∀ i, pderiv i f = 0) : f = C (f.coeff 0) := by
  classical
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra hcon
      exact hm (Finsupp.ext fun j => (not_not.mp (not_exists.mp hcon j)).symm)
    have key : (0 : 𝕜) = f.coeff (m - Finsupp.single i 1 + Finsupp.single i 1) *
        ((((m - Finsupp.single i 1 : ι →₀ ℕ) i : ℕ) : 𝕜) + 1) := by
      have := coeff_pderiv (i := i) f (m - Finsupp.single i 1)
      rw [h i] at this
      exact this
    rw [Finsupp.sub_add_single_one_cancel hi] at key
    have hne : ((((m - Finsupp.single i 1 : ι →₀ ℕ) i : ℕ) : 𝕜) + 1) ≠ 0 := by
      exact Nat.cast_add_one_ne_zero _
    exact (mul_eq_zero.mp key.symm).resolve_right hne

/-- In characteristic `p`, over a perfect field, a nonconstant polynomial all of whose partial
derivatives vanish is a `p`-th power of a polynomial of smaller total degree. -/
theorem exists_pow_eq_of_pderiv_eq_zero (p : ℕ) [hp : Fact p.Prime] [CharP 𝕜 p]
    [PerfectRing 𝕜 p] {ι : Type*} (f : MvPolynomial ι 𝕜) (h : ∀ i, pderiv i f = 0)
    (hf : 0 < f.totalDegree) :
    ∃ g : MvPolynomial ι 𝕜, g ^ p = f ∧ g.totalDegree < f.totalDegree := by
  classical
  have hdvd : ∀ s ∈ f.support, ∀ i, p ∣ s i := by
    intro s hs i
    by_cases hi : s i = 0
    · simp [hi]
    have key : (0 : 𝕜) = f.coeff (s - Finsupp.single i 1 + Finsupp.single i 1) *
        ((((s - Finsupp.single i 1 : ι →₀ ℕ) i : ℕ) : 𝕜) + 1) := by
      have := coeff_pderiv (i := i) f (s - Finsupp.single i 1)
      rw [h i] at this
      exact this
    rw [Finsupp.sub_add_single_one_cancel hi] at key
    have hc : f.coeff s ≠ 0 := mem_support_iff.mp hs
    have hsi : (s - Finsupp.single i 1 : ι →₀ ℕ) i + 1 = s i := by
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
      omega
    have h0 : (((s - Finsupp.single i 1 : ι →₀ ℕ) i + 1 : ℕ) : 𝕜) = 0 := by
      have := (mul_eq_zero.mp key.symm).resolve_left hc
      exact_mod_cast this
    rw [hsi, CharP.cast_eq_zero_iff 𝕜 p] at h0
    exact h0
  let e : (ι →₀ ℕ) → (ι →₀ ℕ) := fun s => s.mapRange (· / p) (Nat.zero_div p)
  let g : MvPolynomial ι 𝕜 :=
    ∑ s ∈ f.support, monomial (e s) ((frobeniusEquiv 𝕜 p).symm (f.coeff s))
  refine ⟨g, ?_, ?_⟩
  · rw [sum_pow_char]
    conv_rhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hes : p • e s = s := by
      ext i
      simp [e, Nat.mul_div_cancel' (hdvd s hs i)]
    rw [monomial_pow, hes, frobeniusEquiv_symm_pow_p]
  · have hp1 : 1 < p := hp.out.one_lt
    calc g.totalDegree ≤ f.totalDegree / p := by
          apply totalDegree_finsetSum_le
          intro s hs
          refine (totalDegree_monomial_le _ _).trans ?_
          rw [Nat.le_div_iff_mul_le hp.out.pos]
          refine le_trans ?_ (le_totalDegree hs)
          rw [Finsupp.sum_of_support_subset (e s) (s := s.support)
            (fun j hj => by
              simp only [e, Finsupp.mem_support_iff, Finsupp.mapRange_apply] at hj ⊢
              intro h0; exact hj (by simp [h0])) _ (fun _ _ => rfl)]
          rw [Finsupp.sum, Finset.sum_mul]
          exact Finset.sum_le_sum fun j _ => by simp [e, Nat.div_mul_le_self]
      _ < f.totalDegree := Nat.div_lt_self hf hp1

/-- A polynomial over an infinite field that vanishes on the torus `{t | ∀ x, t x ≠ 0}` is zero. -/
theorem eq_zero_of_eval_torus [Infinite 𝕜] {κ : Type*} [Fintype κ] (F : MvPolynomial κ 𝕜)
    (h : ∀ t : κ → 𝕜, (∀ x, t x ≠ 0) → eval t F = 0) : F = 0 := by
  have hprod : (∏ x, (X x : MvPolynomial κ 𝕜)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun x _ => X_ne_zero x
  have hmul : F * ∏ x, X x = 0 := by
    apply MvPolynomial.funext
    intro t
    simp only [map_mul, map_prod, eval_X, map_zero]
    by_cases ht : ∀ x, t x ≠ 0
    · simp [h t ht]
    · obtain ⟨x, hx⟩ := not_forall.mp ht
      rw [Finset.prod_eq_zero (Finset.mem_univ x) (not_not.mp hx), mul_zero]
  exact (mul_eq_zero.mp hmul).resolve_right hprod

/-- **Jacobian criterion.** Over an algebraically closed field, if the Jacobian of
`Φ : ι → MvPolynomial κ 𝕜` has full row rank at one point `t₀` (its columns span `ι → 𝕜`),
then `f(Φ) = 0` implies `f = 0`. -/
theorem eq_zero_of_bind₁_eq_zero [IsAlgClosed 𝕜] {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (Φ : ι → MvPolynomial κ 𝕜) (t₀ : κ → 𝕜)
    (hspan : Submodule.span 𝕜
      (Set.range fun x : κ => fun i : ι => eval t₀ (pderiv x (Φ i))) = ⊤) :
    ∀ f : MvPolynomial ι 𝕜, bind₁ Φ f = 0 → f = 0 := by
  classical
  -- a right inverse of the Jacobian at `t₀`
  have hc : ∀ i : ι, ∃ c : κ → 𝕜,
      ∑ x, c x • (fun i' : ι => eval t₀ (pderiv x (Φ i'))) = Pi.single i 1 := by
    intro i
    have hmem : (Pi.single i 1 : ι → 𝕜) ∈ Submodule.span 𝕜
        (Set.range fun x : κ => fun i' : ι => eval t₀ (pderiv x (Φ i'))) := by
      rw [hspan]; exact Submodule.mem_top
    exact (Submodule.mem_span_range_iff_exists_fun 𝕜).mp hmem
  choose c hc using hc
  let J : Matrix ι κ (MvPolynomial κ 𝕜) := Matrix.of fun i x => pderiv x (Φ i)
  let Rm : Matrix κ ι (MvPolynomial κ 𝕜) := Matrix.of fun x i => C (c i x)
  let M : Matrix ι ι (MvPolynomial κ 𝕜) := J * Rm
  have hMeval : (eval t₀).mapMatrix M = 1 := by
    ext i i'
    have hci := congrFun (hc i') i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hci
    simp only [M, J, Rm, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply,
      Matrix.of_apply, map_sum, map_mul, eval_C]
    rw [Matrix.one_apply]
    simp_rw [mul_comm (eval t₀ _) (c i' _)]
    rw [hci, Pi.single_apply]
  have hdet : M.det ≠ 0 := by
    intro h0
    have h1 := RingHom.map_det (eval t₀) M
    rw [h0, map_zero, hMeval, Matrix.det_one] at h1
    exact zero_ne_one h1
  intro f
  induction hd : f.totalDegree using Nat.strong_induction_on generalizing f with
  | _ d ih =>
  intro hf
  -- all `(∂_i f)(Φ)` vanish
  have hu : ∀ i, bind₁ Φ (pderiv i f) = 0 := by
    let u : ι → MvPolynomial κ 𝕜 := fun i => bind₁ Φ (pderiv i f)
    have huJ : Matrix.vecMul u J = 0 := by
      ext x
      simp only [Matrix.vecMul, dotProduct, J, Matrix.of_apply, Pi.zero_apply, u]
      rw [← pderiv_bind₁, hf, map_zero]
    have huM : Matrix.vecMul u M = 0 := by
      rw [← Matrix.vecMul_vecMul, huJ, Matrix.zero_vecMul]
    have h2 : M.det • u = 0 := by
      have h3 := congrArg (fun v => Matrix.vecMul v M.adjugate) huM
      simp only [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul,
        Matrix.vecMul_one, Matrix.zero_vecMul] at h3
      exact h3
    intro i
    have h4 := congrFun h2 i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h4
    exact (mul_eq_zero.mp h4).resolve_left hdet
  rcases Nat.eq_zero_or_pos d with h0 | hpos
  · have hfC := totalDegree_eq_zero_iff_eq_C.mp (hd.trans h0)
    rw [hfC, bind₁_C_right, C_eq_zero] at hf
    rw [hfC, hf, map_zero]
  · have hpos' : 0 < f.totalDegree := hd ▸ hpos
    have hpd : ∀ i, pderiv i f = 0 := fun i =>
      ih _ (hd ▸ totalDegree_pderiv_lt i f hpos') (pderiv i f) rfl (hu i)
    obtain ⟨p, hchar⟩ := ExpChar.exists 𝕜
    cases hchar with
    | zero =>
      have hfC := eq_C_of_pderiv_eq_zero f hpd
      rw [hfC, totalDegree_C] at hpos'
      exact absurd hpos' (lt_irrefl 0)
    | prime hprime =>
      have := Fact.mk hprime
      obtain ⟨g, hg, hgdeg⟩ := exists_pow_eq_of_pderiv_eq_zero p f hpd hpos'
      have hg0 : bind₁ Φ g = 0 := by
        have h1 : bind₁ Φ g ^ p = 0 := by rw [← map_pow, hg, hf]
        exact (pow_eq_zero_iff hprime.ne_zero).mp h1
      rw [← hg, ih _ (hd ▸ hgdeg) g rfl hg0, zero_pow hprime.ne_zero]

end Field

end EpRigidity.K2Dense
