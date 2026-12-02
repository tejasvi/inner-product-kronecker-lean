import EpRigidity.Proofs.M.Basic
import EpRigidity.Proofs.Multilinear

/-!
# Theorem M: the covering reduction (Lemmas 3.7–3.10, Corollary 3.11)

* `binom_poly`: for weights `ā_j ∈ ℕ`, `g ↦ binom(∑_{j∈S} ā_j g_j, d) mod p` on `{0,1}^s` is a
  polynomial of degree `≤ d` (Vandermonde's identity, by induction on `S`).
* `lucas_pow`: `binom(n, p^t) ≡ ⌊n/p^t⌋ (mod p)` (Lucas, Mathlib).
* `pp_poly` (Lemma 3.8): a multilinear `P ∈ 𝔽_p[g]` of degree `≤ p^e − 1` with `≤ (s+1)^{p^e−1}`
  monomials and `P(g) = [∑ a_j g_j ≢ 0 (mod p^e)]` on `{0,1}^s`.
* `int_dvd_iff_primePow` (Lemma 3.9, CRT): `m ∣ L ↔ p^{v_p(m)} ∣ L` for all primes `p ∣ m`.
-/

open Finset MvPolynomial

namespace EpRigidity

namespace ThmM

section Poly

variable {p : ℕ} [hp : Fact p.Prime] {s : ℕ}

/-- The 0/1 point `g` as a vector over `𝔽_p`. -/
def pt01 (g : Fin s → Fin 2) : Fin s → ZMod p := fun j => ((g j : ℕ) : ZMod p)

theorem choose_mul_bit (A : ℕ) (b : Fin 2) (t : ℕ) :
    Nat.choose (A * (b : ℕ)) t = if t = 0 then 1 else (b : ℕ) * Nat.choose A t := by
  rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with h | h <;> subst h
  · simp only [Fin.val_zero, mul_zero, zero_mul]
    split_ifs with h
    · subst h; simp
    · exact Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero h)
  · simp only [Fin.val_one, mul_one, one_mul]
    split_ifs with h
    · subst h; simp
    · rfl

/-- `g ↦ binom(∑_{j∈S} ā_j g_j, d) mod p` is a polynomial of degree `≤ d` on `{0,1}^s`. -/
theorem binom_poly (abar : Fin s → ℕ) (S : Finset (Fin s)) : ∀ d : ℕ,
    ∃ Q : MvPolynomial (Fin s) (ZMod p), Q.totalDegree ≤ d ∧ ∀ g : Fin s → Fin 2,
      eval (pt01 g) Q = ((Nat.choose (∑ j ∈ S, abar j * (g j : ℕ)) d : ℕ) : ZMod p) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro d
    refine ⟨C (if d = 0 then 1 else 0), ?_, fun g => ?_⟩
    · rw [totalDegree_C]
      exact Nat.zero_le _
    · simp only [Finset.sum_empty, eval_C]
      split_ifs with h
      · subst h
        simp
      · rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero h)]
        simp
  | insert j₀ S hj₀ ih =>
    choose Q hQd hQe using ih
    intro d
    refine ⟨Q d + ∑ t ∈ Finset.range d,
      C ((Nat.choose (abar j₀) (t + 1) : ℕ) : ZMod p) * X j₀ * Q (d - (t + 1)), ?_, fun g => ?_⟩
    · refine (totalDegree_add _ _).trans (max_le (hQd d) ?_)
      refine totalDegree_finsetSum_le fun t ht => ?_
      have ht' := Finset.mem_range.mp ht
      refine (totalDegree_mul _ _).trans ?_
      have h1 : (C ((Nat.choose (abar j₀) (t + 1) : ℕ) : ZMod p) * X j₀ :
          MvPolynomial (Fin s) (ZMod p)).totalDegree ≤ 1 := by
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, totalDegree_X]
      have h2 := hQd (d - (t + 1))
      omega
    · rw [Finset.sum_insert hj₀, Nat.add_choose_eq,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
      simp only [choose_mul_bit, Nat.succ_ne_zero, if_false, if_true, one_mul, Nat.sub_zero]
      rw [map_add, map_sum, hQe d, add_comm]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_mul, map_mul, eval_C, eval_X, hQe (d - (t + 1))]
      simp only [pt01]
      ring

theorem lucas_pow (n t : ℕ) : Nat.choose n (p ^ t) ≡ n / p ^ t [MOD p] := by
  induction t generalizing n with
  | zero =>
    simp only [pow_zero, Nat.choose_one_right, Nat.div_one]
    exact Nat.ModEq.refl n
  | succ t ih =>
    have h := @Choose.choose_modEq_choose_mod_mul_choose_div_nat n (p ^ (t + 1)) p _
    have h1 : p ^ (t + 1) % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self p (Nat.succ_ne_zero t))
    have h2 : p ^ (t + 1) / p = p ^ t := by
      rw [pow_succ, Nat.mul_div_cancel _ hp.out.pos]
    rw [h1, h2, Nat.choose_zero_right, one_mul] at h
    have h3 : n / p ^ (t + 1) = n / p / p ^ t := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    rw [h3]
    exact h.trans (ih (n / p))

theorem pow_dvd_iff_digits (n e : ℕ) : p ^ e ∣ n ↔ ∀ t < e, p ∣ n / p ^ t := by
  induction e with
  | zero => simp
  | succ e ih =>
    constructor
    · intro h t ht
      have hpe : p ^ e ∣ n := (pow_dvd_pow p (Nat.le_succ e)).trans h
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | ht
      · exact (ih.mp hpe) t ht
      · subst ht
        obtain ⟨m, rfl⟩ := h
        rw [pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos hp.out.pos _)]
        exact dvd_mul_right p m
    · intro h
      obtain ⟨m, hm⟩ := ih.mpr fun t ht => h t (Nat.lt_succ_of_lt ht)
      have hd : p ∣ m := by
        have := h e (Nat.lt_succ_self e)
        rwa [hm, Nat.mul_div_cancel_left _ (pow_pos hp.out.pos _)] at this
      obtain ⟨m', rfl⟩ := hd
      exact ⟨m', by rw [hm, pow_succ, mul_assoc]⟩

theorem fermat_bit (z : ZMod p) : z ^ (p - 1) = if z = 0 then 0 else 1 := by
  split_ifs with h
  · rw [h, zero_pow]
    have := hp.out.two_le
    omega
  · exact ZMod.pow_card_sub_one_eq_one h

theorem geom_bound (e : ℕ) : ∑ t ∈ Finset.range e, (p - 1) * p ^ t = p ^ e - 1 := by
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  have h : ((∑ t ∈ Finset.range e, (p - 1) * p ^ t : ℕ) : ℤ) = ((p ^ e - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hp.out.pos)]
    push_cast [Nat.cast_sub hp1]
    rw [← Finset.mul_sum, mul_comm, geom_sum_mul]
  exact_mod_cast h

/-- The digit polynomials combined (Lemma 3.8): a multilinear polynomial for
`[∑ a_j g_j ≢ 0 (mod p^e)]`. -/
theorem pp_poly (e : ℕ) (a : Fin s → ℤ) : ∃ P : MvPolynomial (Fin s) (ZMod p),
    P.totalDegree ≤ p ^ e - 1 ∧ (∀ μ ∈ P.support, ∀ j, μ j ≤ 1) ∧
    P.support.card ≤ (s + 1) ^ (p ^ e - 1) ∧
    ∀ g : Fin s → Fin 2, eval (pt01 g) P =
      if ((p ^ e : ℕ) : ℤ) ∣ ∑ j, a j * ((g j : ℕ) : ℤ) then 0 else 1 := by
  classical
  have hP0 : (0 : ℤ) < ((p ^ e : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.out.pos e
  set abar : Fin s → ℕ := fun j => (a j % ((p ^ e : ℕ) : ℤ)).toNat with habar
  choose Q hQd hQe using fun t => binom_poly (p := p) abar univ (p ^ t)
  set G : MvPolynomial (Fin s) (ZMod p) := 1 - ∏ t ∈ Finset.range e, (1 - Q t ^ (p - 1))
    with hG
  have hGd : G.totalDegree ≤ p ^ e - 1 := by
    refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_one]; exact Nat.zero_le _) ?_)
    refine (totalDegree_finset_prod _ _).trans ?_
    rw [← geom_bound e]
    refine Finset.sum_le_sum fun t _ => ?_
    refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_one]; exact Nat.zero_le _) ?_)
    refine (totalDegree_pow _ _).trans ?_
    exact Nat.mul_le_mul_left _ (hQd t)
  obtain ⟨P, hPd, hml, hcard, hev⟩ := multilinearize G hGd
  refine ⟨P, hPd, hml, hcard, fun g => ?_⟩
  show eval (fun j => ((g j : ℕ) : ZMod p)) P = _
  rw [hev g, hG]
  simp only [map_sub, map_one, map_prod, map_pow]
  -- the values of the digit polynomials
  have hdig : ∀ t, eval (fun j => ((g j : ℕ) : ZMod p)) (Q t) =
      (((∑ j, abar j * (g j : ℕ)) / p ^ t : ℕ) : ZMod p) := by
    intro t
    have := hQe t g
    rw [show (fun j => ((g j : ℕ) : ZMod p)) = pt01 g from rfl, this]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (lucas_pow _ t)
  simp only [hdig]
  -- `L̄ ≡ L (mod p^e)`
  have hcong : ((p ^ e : ℕ) : ℤ) ∣ ∑ j, a j * ((g j : ℕ) : ℤ) ↔
      p ^ e ∣ ∑ j, abar j * (g j : ℕ) := by
    rw [← Int.natCast_dvd_natCast]
    push_cast
    have hab : ∀ j, ((abar j : ℕ) : ℤ) = a j % ((p ^ e : ℕ) : ℤ) := fun j =>
      Int.toNat_of_nonneg (Int.emod_nonneg _ hP0.ne')
    simp only [hab]
    have hdiff : (∑ j, a j * ((g j : ℕ) : ℤ)) - ∑ j, a j % ((p ^ e : ℕ) : ℤ) * ((g j : ℕ) : ℤ) =
        ((p ^ e : ℕ) : ℤ) * ∑ j, a j / ((p ^ e : ℕ) : ℤ) * ((g j : ℕ) : ℤ) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := Int.emod_add_ediv_mul (a j) ((p ^ e : ℕ) : ℤ)
      push_cast at this ⊢
      linear_combination (-((g j : ℕ) : ℤ)) * this
    constructor
    · intro h
      have := dvd_sub h (Dvd.intro _ hdiff.symm)
      simpa using this
    · intro h
      have := dvd_add h (Dvd.intro _ hdiff.symm)
      simpa using this
  rw [if_congr hcong rfl rfl]
  by_cases hd : p ^ e ∣ ∑ j, abar j * (g j : ℕ)
  · rw [if_pos hd, Finset.prod_eq_one, sub_self]
    intro t ht
    have := (pow_dvd_iff_digits _ e).mp hd t (Finset.mem_range.mp ht)
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr this, fermat_bit, if_pos rfl, sub_zero]
  · rw [if_neg hd]
    have hex : ∃ t < e, ¬ p ∣ (∑ j, abar j * (g j : ℕ)) / p ^ t := by
      by_contra hcon
      push_neg at hcon
      exact hd ((pow_dvd_iff_digits _ e).mpr hcon)
    obtain ⟨t, ht, hnd⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr ht), sub_zero]
    rw [fermat_bit, if_neg (fun h => hnd ((ZMod.natCast_eq_zero_iff _ _).mp h)), sub_self]

end Poly

/-! ## The Chinese remainder theorem over the prime-power factors (Lemma 3.9) -/

theorem int_dvd_iff_primePow (m : ℕ) (hm : m ≠ 0) (L : ℤ) :
    (m : ℤ) ∣ L ↔ ∀ p ∈ m.primeFactors, ((p ^ m.factorization p : ℕ) : ℤ) ∣ L := by
  constructor
  · intro h p _
    exact (Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd m p)).trans h
  · intro h
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    by_cases hL : L.natAbs = 0
    · rw [hL]
      exact dvd_zero m
    · rw [← Nat.factorization_le_iff_dvd hm hL, Finsupp.le_def]
      intro p
      by_cases hp : p ∈ m.primeFactors
      · have hd := h p hp
        rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] at hd
        exact (Nat.Prime.pow_dvd_iff_le_factorization (Nat.prime_of_mem_primeFactors hp) hL).mp hd
      · have h0 : m.factorization p = 0 := by
          rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
          exact hp
        rw [h0]
        exact Nat.zero_le _

theorem primePow_le_Dm (m p : ℕ) (hp : p ∈ m.primeFactors) : p ^ m.factorization p - 1 ≤ Dm m :=
  Finset.le_sup (f := fun p => p ^ m.factorization p - 1) hp

/-! ## Block structure of products of `SYM_w` gates (Lemma 3.10) -/

section Young

variable {k w s : ℕ}

/-- The weights of the gates `j ∈ S` at position `i`, shifted into `Fin (2w+1)`. -/
def wvec (g : Fin s → SymGate k w) (S : Finset (Fin s)) (i : Fin k) : S → Fin (2 * w + 1) :=
  fun j => ⟨((g j).u i + w).toNat, by
    have h := abs_le.mp ((g j).hu i)
    omega⟩

theorem wvec_val (g : Fin s → SymGate k w) (S : Finset (Fin s)) (i : Fin k) (j : S) :
    (((wvec g S i j : ℕ) : ℤ)) - w = (g j).u i := by
  have h := abs_le.mp ((g j).hu i)
  simp only [wvec]
  rw [Int.toNat_of_nonneg (by omega)]
  ring

theorem sum_by_blocks {c : ℕ} (lab : Fin k → Fin c) (f : Fin c → ℤ) (u : Finset (Fin k)) :
    ∑ i ∈ u, f (lab i) = ∑ b, f b * ((ct lab u b : ℕ) : ℤ) := by
  classical
  rw [← Finset.sum_fiberwise u lab (fun i => f (lab i))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2]), Finset.sum_const,
    nsmul_eq_mul, mul_comm]
  rfl

/-- **Lemma 3.10.**  A product of the gates `j ∈ S` depends on `x` only through its count vector on
a labeling with at most `(2w+1)^{|S|} ≤ c` blocks. -/
theorem young_struct (g : Fin s → SymGate k w) (S : Finset (Fin s)) (c : ℕ)
    (hc : (2 * w + 1) ^ S.card ≤ c) :
    ∃ (lab : Fin k → Fin c) (Φ : (Fin c → ℕ) → BVec k → Prop),
      ∀ x y : BVec k, (∀ j ∈ S, (g j).fires x y) ↔ Φ (ct lab (supp x)) y := by
  classical
  have hcard : Fintype.card (S → Fin (2 * w + 1)) ≤ Fintype.card (Fin c) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    exact hc
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  let lab : Fin k → Fin c := fun i => emb (wvec g S i)
  let val : S → Fin c → ℤ := fun j b =>
    if h : ∃ v, emb v = b then ((h.choose j : ℕ) : ℤ) - w else 0
  have hval : ∀ j : S, ∀ i, val j (lab i) = (g j).u i := by
    intro j i
    have h : ∃ v, emb v = lab i := ⟨wvec g S i, rfl⟩
    simp only [val, dif_pos h]
    have hv : h.choose = wvec g S i := emb.injective h.choose_spec
    rw [hv, wvec_val]
  have hlin : ∀ j : S, ∀ x y : BVec k, linZ (g j).u (g j).v x y =
      (∑ b, val j b * ((ct lab (supp x) b : ℕ) : ℤ)) + ∑ i, (g j).v i * ((y i : ℕ) : ℤ) := by
    intro j x y
    unfold linZ
    congr 1
    rw [← sum_by_blocks lab (val j) (supp x)]
    have : ∀ i, (g j).u i * ((x i : ℕ) : ℤ) = if i ∈ supp x then val j (lab i) else 0 := by
      intro i
      rw [hval]
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
      generalize x i = a
      rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with h | h <;> subst h <;> simp
    rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_ite_mem, Finset.univ_inter]
  refine ⟨lab, fun cv y => ∀ j : S, (g j).G ((∑ b, val j b * ((cv b : ℕ) : ℤ)) +
    ∑ i, (g j).v i * ((y i : ℕ) : ℤ)) = true, fun x y => ?_⟩
  constructor
  · intro h j
    have := h j j.2
    rwa [SymGate.fires, hlin] at this
  · intro h j hj
    have := h ⟨j, hj⟩
    rw [SymGate.fires, hlin ⟨j, hj⟩]
    exact this

end Young

/-! ## The covers (Corollary 3.11) -/

theorem prod_bits_eq {F : Type*} [CommRing F] {s : ℕ} (z : Fin s → Fin 2) (T : Finset (Fin s)) :
    (∏ i ∈ T, ((z i : ℕ) : F)) = if ∀ i ∈ T, z i = 1 then 1 else 0 := by
  classical
  split_ifs with h
  · exact Finset.prod_eq_one fun i hi => by rw [h i hi]; simp
  · push_neg at h
    obtain ⟨i, hi, hzi⟩ := h
    refine Finset.prod_eq_zero hi ?_
    have : z i = 0 := by
      rcases Fin.exists_fin_two.mp ⟨z i, rfl⟩ with h' | h'
      · exact h'
      · exact absurd h' hzi
    rw [this]
    simp

theorem eval_multilinear {F : Type*} [CommRing F] {s : ℕ} (P : MvPolynomial (Fin s) F)
    (hml : ∀ μ ∈ P.support, ∀ j, μ j ≤ 1) (z : Fin s → Fin 2) :
    eval (fun j => ((z j : ℕ) : F)) P =
      ∑ μ ∈ P.support, P.coeff μ * (if ∀ i ∈ μ.support, z i = 1 then 1 else 0) := by
  classical
  rw [eval_eq]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  congr 1
  rw [← prod_bits_eq z μ.support]
  refine Finset.prod_congr rfl fun i hi => ?_
  have h1 : μ i = 1 := le_antisymm (hml μ hμ i)
    (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
  rw [h1, pow_one]

open scoped Classical in
/-- **Corollary 3.11**: the cover for one prime `p ∣ m` is, for each `y`, a Young sum in `x` with
at most `(s+1)^{D}` pieces, each with at most `c = (2w+1)^D` blocks. -/
theorem cover {m w k s : ℕ} (a : Fin s → ℤ) (g : Fin s → SymGate k w) (p : ℕ)
    (hp : p ∈ m.primeFactors) :
    ∃ (𝒥 : Finset (Fin s →₀ ℕ)) (lab : (Fin s →₀ ℕ) → Fin k → Fin ((2 * w + 1) ^ Dm m))
      (φ : BVec k → (Fin s →₀ ℕ) → (Fin ((2 * w + 1) ^ Dm m) → ℕ) → ZMod p),
      𝒥.card ≤ (s + 1) ^ Dm m ∧ ∀ x y : BVec k, youngSum 𝒥 lab (φ y) (supp x) =
        if ((p ^ m.factorization p : ℕ) : ℤ) ∣
            ∑ j, a j * (if (g j).fires x y then (1 : ℤ) else 0) then 0 else 1 := by
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  obtain ⟨P, hPd, hml, hcard, hev⟩ := pp_poly (p := p) (m.factorization p) a
  have hD := primePow_le_Dm m p hp
  have hsupp : ∀ μ ∈ P.support, (2 * w + 1) ^ μ.support.card ≤ (2 * w + 1) ^ Dm m := by
    intro μ hμ
    refine Nat.pow_le_pow_right (by omega) ?_
    calc μ.support.card = ∑ j ∈ μ.support, 1 := by simp
      _ ≤ ∑ j ∈ μ.support, μ j := Finset.sum_le_sum fun j hj =>
          Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
      _ = μ.sum (fun _ e => e) := rfl
      _ ≤ P.totalDegree := le_totalDegree hμ
      _ ≤ _ := hPd.trans hD
  have hY : ∀ μ : Fin s →₀ ℕ, ∃ (lab : Fin k → Fin ((2 * w + 1) ^ Dm m))
      (Φ : (Fin ((2 * w + 1) ^ Dm m) → ℕ) → BVec k → Prop),
      μ ∈ P.support → ∀ x y : BVec k,
        (∀ j ∈ μ.support, (g j).fires x y) ↔ Φ (ct lab (supp x)) y := by
    intro μ
    by_cases hμ : μ ∈ P.support
    · obtain ⟨lab, Φ, h⟩ := young_struct g μ.support _ (hsupp μ hμ)
      exact ⟨lab, Φ, fun _ => h⟩
    · exact ⟨fun _ => ⟨0, by positivity⟩, fun _ _ => True, fun h => absurd h hμ⟩
  choose lab Φ hΦ using hY
  refine ⟨P.support, lab, fun y μ cv => P.coeff μ * (if Φ μ cv y then 1 else 0), ?_, ?_⟩
  · exact hcard.trans (Nat.pow_le_pow_right (by omega) hD)
  · intro x y
    let z : Fin s → Fin 2 := fun j => if (g j).fires x y then 1 else 0
    have hz := hev z
    rw [show pt01 z = fun j => ((z j : ℕ) : ZMod p) from rfl, eval_multilinear P hml z] at hz
    have hsum : (∑ j, a j * ((z j : ℕ) : ℤ)) =
        ∑ j, a j * (if (g j).fires x y then (1 : ℤ) else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [z]
      split_ifs <;> simp
    rw [hsum] at hz
    rw [← hz]
    unfold youngSum
    refine Finset.sum_congr rfl fun μ hμ => ?_
    show P.coeff μ * (if Φ μ (ct (lab μ) (supp x)) y then 1 else 0) =
      P.coeff μ * (if ∀ i ∈ μ.support, z i = 1 then 1 else 0)
    congr 1
    have hiff : (∀ i ∈ μ.support, z i = 1) ↔ Φ μ (ct (lab μ) (supp x)) y := by
      rw [← hΦ μ hμ x y]
      refine forall₂_congr fun i _ => ?_
      simp only [z]
      split_ifs with h <;> simp [h]
    by_cases h : Φ μ (ct (lab μ) (supp x)) y
    · rw [if_pos h, if_pos (hiff.mpr h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mp h'))]

end ThmM

end EpRigidity
