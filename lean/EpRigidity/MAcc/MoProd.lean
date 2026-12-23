import EpRigidity.MAcc.MoProdStatements
import EpRigidity.MAcc.ProdCover
import EpRigidity.Proofs.V4.MoFinal

/-!
# Theorem 3.40 for products under the Chinese remainder theorem and their complements

This is the one-party analogue of `MAcc/Prod.lean`, with `D = D(m)`. Let the accepting set (or its
complement) correspond to `∏_p B_p`. Then the covers `[L mod p^{v_p(m)} ∉ B_p]` (`pp_coverP_gen`,
which uses `pp_poly_gen`) are Young sums of `m'`-periodic pieces. On one residue class `r₀` of `|x|`
modulo `q` all of them vanish, and on another class `r₁` some cover is nonzero at every point
(`top_cases_prod`). The one-party one-sided lemma (Lemma 3.42) and the density step then finish the
proof, as in `MoThm.Mo_thm_of_osl`, which this proof follows.
-/

open Finset

namespace EpRigidity

namespace MAcc

open ThmM MwCover MoCover MoThm

variable {k s : ℕ}

open Classical in
/-- Corollary 3.11 with periodic pieces, for an arbitrary set of residues modulo `p^{v_p(m)}`. -/
theorem pp_coverP_gen {m p : ℕ} (hp : p ∈ m.primeFactors) (a : Fin s → ℤ)
    (g : Fin s → BVec k → BVec k → Prop) {D c κ : ℕ} (hc : 1 ≤ c) (hY : GateYoungP g D c κ)
    (hD : p ^ m.factorization p - 1 ≤ D) (B : Set (ZMod (p ^ m.factorization p))) :
    ∃ (𝒥 : Finset (Fin s →₀ ℕ)) (lab : (Fin s →₀ ℕ) → Fin k → Fin c)
      (φ : BVec k → (Fin s →₀ ℕ) → (Fin c → ℕ) → ZMod p),
      𝒥.card ≤ (s + 1) ^ D ∧ (∀ y μ, PeriodicPiece κ (φ y μ)) ∧
      ∀ x y : BVec k, youngSum 𝒥 lab (φ y) (supp x) =
        if (((∑ j, a j * (if g j x y then (1 : ℤ) else 0) : ℤ)) :
          ZMod (p ^ m.factorization p)) ∈ B then 0 else 1 := by
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  obtain ⟨P, hPd, hml, hcard, hev⟩ := pp_poly_gen (p := p) (m.factorization p) a B
  obtain ⟨lab, φ, hper, hφ⟩ := poly_youngP g hc hY P hml (hPd.trans hD)
  refine ⟨P.support, lab, φ, hcard.trans (Nat.pow_le_pow_right (by omega) hD), hper,
    fun x y => ?_⟩
  rw [hφ, hev, sum_zvec]

open Classical in
/-- **The top gate for products.** If `[∑ a_j G_j(x) mod m ∈ A]`, with `A` or `Aᶜ` a product
`∏_p B_p`, computes `MOD_q^R` with `∅ ≠ R ≠ ℤ_q`, then the product holds on one residue class `r₀` of
`|x|` modulo `q` and fails everywhere on another class `r₁`. -/
theorem top_cases_prod {q m n s : ℕ} (hq : 2 ≤ q) (G : Fin s → BVec n → Prop) (a : Fin s → ℤ)
    (A : Set (ZMod m)) (hprod : IsCRTProduct m A ∨ IsCRTProduct m Aᶜ) (R : Set (ZMod q))
    (hR0 : R.Nonempty) (hR1 : R ≠ Set.univ)
    (hcomp : ∀ x, modTop m A a (fun j => G j x) ↔ modqR q R x) :
    ∃ (B : (p : ℕ) → Set (ZMod (p ^ m.factorization p))) (r₀ r₁ : ℕ),
      (∀ x, (supp x).card % q = r₀ % q → ∀ p ∈ m.primeFactors,
        (((∑ j, a j * (if G j x then (1 : ℤ) else 0) : ℤ)) : ZMod (p ^ m.factorization p)) ∈
          B p) ∧
      (∀ x, (supp x).card % q = r₁ % q → ¬ ∀ p ∈ m.primeFactors,
        (((∑ j, a j * (if G j x then (1 : ℤ) else 0) : ℤ)) : ZMod (p ^ m.factorization p)) ∈
          B p) := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨ρ₀, hρ₀⟩ := hR0
  obtain ⟨ρ₁, hρ₁⟩ : ∃ ρ, ρ ∉ R := by
    by_contra h
    push Not at h
    exact hR1 (Set.eq_univ_of_forall h)
  have hmod : ∀ x, modTop m A a (fun j => G j x) ↔
      (((∑ j, a j * (if G j x then (1 : ℤ) else 0) : ℤ)) : ZMod m) ∈ A := by
    intro x
    unfold modTop
    push_cast
    rfl
  have hlev : ∀ (x : BVec n) (ρ : ZMod q), (supp x).card % q = ρ.val % q →
      (modqR q R x ↔ ρ ∈ R) := by
    intro x ρ h
    unfold modqR
    rw [show (((supp x).card : ℕ) : ZMod q) = ρ by
      rw [← ZMod.natCast_zmod_val ρ]
      exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h]
  rcases hprod with ⟨B, hB⟩ | ⟨B, hB⟩
  · refine ⟨B, ρ₀.val, ρ₁.val, fun x hx => ?_, fun x hx hall => ?_⟩
    · exact (hB _).mp ((hmod x).mp ((hcomp x).mpr ((hlev x ρ₀ hx).mpr hρ₀)))
    · exact hρ₁ ((hlev x ρ₁ hx).mp ((hcomp x).mp ((hmod x).mpr ((hB _).mpr hall))))
  · refine ⟨B, ρ₁.val, ρ₀.val, fun x hx => ?_, fun x hx hall => ?_⟩
    · exact (hB _).mp fun hA => hρ₁ ((hlev x ρ₁ hx).mp ((hcomp x).mp ((hmod x).mpr hA)))
    · exact ((hB _).mpr hall) ((hmod x).mp ((hcomp x).mpr ((hlev x ρ₀ hx).mpr hρ₀)))

theorem card_primeFactors_le_sq {m : ℕ} (hm : 2 ≤ m) :
    (m.primeFactors.card : ℝ) ≤ (m : ℝ) ^ 2 := by
  have h1 : m.primeFactors.card ≤ m := by
    calc m.primeFactors.card ≤ m.divisors.card := Finset.card_le_card (fun p hp =>
          Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hp, by omega⟩)
      _ ≤ m := Nat.card_divisors_le_self m
  have h2 : m ≤ m ^ 2 := Nat.le_self_pow (by norm_num) m
  exact_mod_cast h1.trans h2

open Classical in
theorem Mo_thm_prod_holds : Mo_thm_prod := by
  intro q m m' hq hm hm' hcop
  have hD1 : 1 ≤ Dm m := Dm_pos m hm
  have hc2 : 2 ≤ m' ^ Dm m := le_trans hm' (Nat.le_self_pow (by omega) m')
  have hcop' : Nat.Coprime m' q := (Nat.Coprime.coprime_mul_left_right hcop).symm
  have hpq : ∀ p ∈ m.primeFactors, ¬ p ∣ q := fun p hp hpq => by
    have hpq' := Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
      (Nat.Coprime.coprime_mul_right_right hcop).symm
    exact (Nat.prime_of_mem_primeFactors hp).one_lt.ne'
      (Nat.eq_one_of_dvd_coprimes hpq' (dvd_refl p) hpq)
  obtain ⟨k₀, hk₀⟩ := MoOSL.Mo_lem_osl_holds q m' (m' ^ Dm m) hq hm' hcop' hc2
  set D : ℕ := Dm m with hDdef
  set c : ℕ := m' ^ D with hcdef
  have hc1 : 1 ≤ c := by omega
  set ε : ℝ := epsMo m' q c with hεdef
  have hε : 2 * ε ≤ 1 / (10 ^ 4 * (c : ℝ) ^ 2) := two_epsMo_le m' q c hm' (by omega) hc1
  set K : ℝ := 2 * (c : ℝ) ^ 2 * (m : ℝ) ^ 2 * 2 ^ (q - 1) with hKdef
  refine ⟨max k₀ (max (q - 1) (⌈10 ^ 4 * (c : ℝ) ^ 2 * Real.log K⌉₊ + 1)),
    fun n s R A hn hR0 hR1 hprod hcomp => ?_⟩
  rw [max_le_iff, max_le_iff] at hn
  obtain ⟨hnk, hnq, hnlog⟩ := hn
  by_contra hlt
  push Not at hlt
  have hsD := pow_le_exp_of_lt hD1 ε hlt
  obtain ⟨a, w, B, hf⟩ := hcomp
  -- the top gate
  obtain ⟨Bp, r₀, r₁, hr₀, hr₁⟩ :=
    top_cases_prod hq (fun j x => modGate1 m' (w j) (B j) x) a A hprod R hR0 hR1 hf
  -- the covers
  have : NeZero m' := ⟨by omega⟩
  have hY : GateYoungP (fun j (x : BVec n) (_ : BVec n) => modGate1 m' (w j) (B j) x) D c m' :=
    gateYoung_lin _ w (fun _ _ => 0) B (fun j x y => by rw [add_zero]; exact modGate1_iff _ _ _)
  have hcov := fun p (hp : p ∈ m.primeFactors) =>
    pp_coverP_gen hp a (fun j (x : BVec n) (_ : BVec n) => modGate1 m' (w j) (B j) x) hc1 hY
      (primePow_le_Dm m p hp) (Bp p)
  choose! 𝒥 lab φ hJ hper hval using hcov
  set y₀ : BVec n := fun _ => 0 with hy₀
  have hJR : ∀ p ∈ m.primeFactors, ((𝒥 p).card : ℝ) ≤ Real.exp (ε * n) := fun p hp =>
    le_trans (by exact_mod_cast hJ p hp) hsD
  -- by Lemma 3.42, the covers vanish at generic sets
  have hgen : ∀ p ∈ m.primeFactors, ∀ X : Finset (Fin n), Generic1 (𝒥 p) (lab p) X →
      youngSum (𝒥 p) (lab p) (φ p y₀) X = 0 := by
    intro p hp X hX
    refine hk₀ p (Nat.prime_of_mem_primeFactors hp) (hpq p hp) n hnk (Fin s →₀ ℕ) (𝒥 p)
      (lab p) (φ p y₀) (fun J _ => hper p hp y₀ J) (hJR p hp) r₀ (fun U hU => ?_) X hX
    have hu : supp ((suppEquiv n).symm U) = U := (suppEquiv n).apply_symm_apply U
    rw [← hu, hval p hp, ite_eq_left]
    exact hr₀ _ (by rw [hu]; exact hU) p hp
  -- the set where the product fails
  set L : BVec n → ℤ := fun x => ∑ j, a j * (if modGate1 m' (w j) (B j) x then (1 : ℤ) else 0)
    with hLdef
  set E : ℝ := Real.exp (-(n / (10 ^ 4 * (c : ℝ) ^ 2))) with hEdef
  have hsub : (univ.filter fun x : BVec n =>
        ¬ ∀ p ∈ m.primeFactors, ((L x : ℤ) : ZMod (p ^ m.factorization p)) ∈ Bp p) ⊆
      m.primeFactors.biUnion fun p => univ.filter fun x : BVec n =>
        ¬ Generic1 (𝒥 p) (lab p) (supp x) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    push Not at hx
    obtain ⟨p, hp, hnot⟩ := hx
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨p, hp, fun hg => ?_⟩
    have h0 := hgen p hp _ hg
    rw [hval p hp x y₀, ite_eq_right hnot] at h0
    have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    exact one_ne_zero h0
  have hcardpf := card_primeFactors_le_sq hm
  have hupper : ((univ.filter fun x : BVec n =>
        ¬ ∀ p ∈ m.primeFactors, ((L x : ℤ) : ZMod (p ^ m.factorization p)) ∈ Bp p).card : ℝ) ≤
      (m : ℝ) ^ 2 * (2 * (c : ℝ) ^ 2 * E * 2 ^ n) := by
    calc ((univ.filter fun x : BVec n =>
          ¬ ∀ p ∈ m.primeFactors, ((L x : ℤ) : ZMod (p ^ m.factorization p)) ∈ Bp p).card : ℝ)
        ≤ ∑ p ∈ m.primeFactors, ((univ.filter fun x : BVec n =>
            ¬ Generic1 (𝒥 p) (lab p) (supp x)).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ m.primeFactors, 2 * (c : ℝ) ^ 2 * E * 2 ^ n := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [card_supp_filter (fun X => ¬ Generic1 (𝒥 p) (lab p) X)]
          have h1 := card_not_generic1 n c (by omega) (𝒥 p) (lab p)
          have h2 := rare_bound hc1 ε ((𝒥 p).card : ℝ) hε (Nat.cast_nonneg _) (hJR p hp)
          calc _ ≤ 2 * ((c : ℝ) * (𝒥 p).card) ^ 2 * Real.exp (-(n / (5000 * (c : ℝ) ^ 2))) *
                2 ^ n := h1
            _ = 2 * (((c : ℝ) * (𝒥 p).card) ^ 2 * Real.exp (-(n / (5000 * (c : ℝ) ^ 2)))) *
                2 ^ n := by ring
            _ ≤ 2 * ((c : ℝ) ^ 2 * E) * 2 ^ n := by gcongr
            _ = 2 * (c : ℝ) ^ 2 * E * 2 ^ n := by ring
      _ = m.primeFactors.card * (2 * (c : ℝ) ^ 2 * E * 2 ^ n) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) ^ 2 * (2 * (c : ℝ) ^ 2 * E * 2 ^ n) := by
          gcongr
  -- it contains a residue class
  have hlower : (2 : ℝ) ^ n ≤
      ((univ.filter fun x : BVec n =>
        ¬ ∀ p ∈ m.primeFactors, ((L x : ℤ) : ZMod (p ^ m.factorization p)) ∈ Bp p).card : ℝ) *
        2 ^ (q - 1) := by
    have h1 := card_bvec_level_ge n q r₁ (by omega) hnq
    have h2 : (univ.filter fun x : BVec n => (supp x).card % q = r₁ % q) ⊆
        univ.filter fun x : BVec n =>
          ¬ ∀ p ∈ m.primeFactors, ((L x : ℤ) : ZMod (p ^ m.factorization p)) ∈ Bp p := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hr₁ x hx
    have h3 := Nat.mul_le_mul_right (2 ^ (q - 1)) (Finset.card_le_card h2)
    exact_mod_cast h1.trans h3
  -- contradiction
  refine exp_contra hc1 K ?_ (lt_of_ceil_add_one_le hnlog)
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have := hlower.trans (mul_le_mul_of_nonneg_right hupper (by positivity))
  rw [hKdef, ← hEdef]
  nlinarith

end MAcc

end EpRigidity
