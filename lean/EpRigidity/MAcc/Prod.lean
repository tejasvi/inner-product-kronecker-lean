import EpRigidity.MAcc.ProdCover
import EpRigidity.Proofs.M.OSL

/-!
# Theorem 3.3 for products under the Chinese remainder theorem and their complements

Let the accepting set `A` correspond to `∏_p B_p`. The circuit accepts iff every cover
`F_p = [L mod p^{v_p(m)} ∉ B_p]` (`cover_gen`) vanishes. On one residue class `⟨x, y⟩ ≡ r (mod q)` the
circuit accepts (`r = 0` for `IP_q`, `r = 1` for `¬ IP_q`), so every `F_p` vanishes there, and the
one-sided lemma (Theorem 3.14, in the form of Lemma 3.16) shows that `F_p` is nonzero only at
non-generic pairs. The rejecting set is a level set of constant density and is covered by the
supports of the `F_p`. If `Aᶜ` is a product, the same argument applies to the rejecting set in place
of the accepting set. The proof follows `ThmM.M_thm_of_osl` step by step.
-/

open Finset

namespace EpRigidity

namespace MAcc

open ThmM

open scoped Classical in
theorem M_thm_prod_holds : M_thm_prod := by
  intro q m w hq hm hcop hw
  have hosl : OSL := osl_holds
  have hD1 := Dm_pos m hm
  have hc3 : 3 ≤ (2 * w + 1) ^ Dm m :=
    le_trans (by omega) (Nat.le_self_pow (by omega) (2 * w + 1))
  have hcop' : ∀ p ∈ m.primeFactors, ¬ p ∣ q := fun p hp hpq => by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpq' := Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp) hcop
    exact hpp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hpq' (dvd_refl p) hpq)
  have hk0 : ∀ p ∈ m.primeFactors, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ (ι : Type) (𝒥 : Finset ι) (lab : ι → Fin k → Fin ((2 * w + 1) ^ Dm m))
        (φ : ι → (Fin ((2 * w + 1) ^ Dm m) → ℕ) → ZMod p),
        (𝒥.card : ℝ) ≤ Real.exp (epsM ((2 * w + 1) ^ Dm m) q * k) →
        ∀ (Y : Finset (Fin k)) (r : ℕ),
          (∀ u : Finset (Fin k), (u ∩ Y).card % q = r % q → youngSum 𝒥 lab φ u = 0) →
          ∀ x : Finset (Fin k), Generic 𝒥 lab Y x → youngSum 𝒥 lab φ x = 0 :=
    fun p hp => hosl q p _ (Nat.prime_of_mem_primeFactors hp) hq (hcop' p hp) (by omega)
  choose! k0 hk0 using hk0
  set c : ℕ := (2 * w + 1) ^ Dm m with hcdef
  set D : ℕ := Dm m with hDdef
  set ε : ℝ := epsM c q with hεdef
  have hrm := primeFactors_card_pos m hm
  set A : ℝ := 6 * (c : ℝ) ^ 2 * m.primeFactors.card * 4 ^ (q - 1) with hAdef
  have hA1 : 1 ≤ A := by
    have h1 : (1 : ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
    have h2 : (1 : ℝ) ≤ m.primeFactors.card := by exact_mod_cast hrm
    have h3 : (1 : ℝ) ≤ 4 ^ (q - 1) := one_le_pow₀ (by norm_num)
    have h4 : (1 : ℝ) ≤ (c : ℝ) ^ 2 := one_le_pow₀ h1
    rw [hAdef]
    nlinarith [mul_le_mul h4 h2 zero_le_one (by positivity),
      mul_le_mul (mul_le_mul h4 h2 zero_le_one (by positivity)) h3 zero_le_one (by positivity)]
  refine ⟨max (m.primeFactors.sup k0) (max (q - 1) (⌈10 ^ 4 * (c : ℝ) ^ 2 * Real.log A⌉₊ + 1)),
    fun k s Aset hk hprod hcomp => ?_⟩
  rw [max_le_iff, max_le_iff] at hk
  obtain ⟨hkK, hkq, hklog⟩ := hk
  by_contra hlt
  push Not at hlt
  have hcpos : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hsD : ((s : ℝ) + 1) ^ D < Real.exp (ε * k) := by
    calc ((s : ℝ) + 1) ^ D < (Real.exp (ε * k / D)) ^ D :=
          pow_lt_pow_left₀ hlt (by positivity) (by omega)
      _ = Real.exp (ε * k) := by
          rw [← Real.exp_nat_mul]
          congr 1
          have : (D : ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
          field_simp
  obtain ⟨a, g, hf⟩ := hcomp
  set L : BVec k → BVec k → ℤ := fun x y => ∑ j, a j * (if (g j).fires x y then (1 : ℤ) else 0)
    with hLdef
  have hmod : ∀ (A' : Set (ZMod m)) (x y : BVec k),
      modTop m A' a (fun j => (g j).fires x y) ↔ ((L x y : ℤ) : ZMod m) ∈ A' := by
    intro A' x y
    unfold modTop
    simp only [hLdef]
    push_cast
    rfl
  have h1q : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
  -- normal form: some product `∏ B_p` holds on the level set `r` and fails exactly on a level set
  have hcase : ∃ (B : (p : ℕ) → Set (ZMod (p ^ m.factorization p))) (r : ℕ),
      (∀ x y, ip x y % q = r % q →
        ∀ p ∈ m.primeFactors, ((L x y : ℤ) : ZMod (p ^ m.factorization p)) ∈ B p) ∧
      ((∀ x y, (¬ ∀ p ∈ m.primeFactors, ((L x y : ℤ) : ZMod (p ^ m.factorization p)) ∈ B p) ↔
          ip x y % q = 0) ∨
        (∀ x y, (¬ ∀ p ∈ m.primeFactors, ((L x y : ℤ) : ZMod (p ^ m.factorization p)) ∈ B p) ↔
          ip x y % q ≠ 0)) := by
    rcases hprod with ⟨B, hB⟩ | ⟨B, hB⟩
    · have e : ∀ x y, (∀ p ∈ m.primeFactors, ((L x y : ℤ) : ZMod (p ^ m.factorization p)) ∈ B p) ↔
          modTop m Aset a (fun j => (g j).fires x y) := fun x y => by
        rw [← hB (L x y), hmod]
      rcases hf with hf | hf
      · -- `A` a product, `IP_q`: the product holds exactly on `⟨x, y⟩ ≡ 0`
        refine ⟨B, 0, fun x y h => (e x y).mpr ((hf x y).mpr ?_), Or.inr fun x y =>
          (not_congr (e x y)).trans (not_congr (hf x y))⟩
        rw [Nat.zero_mod] at h
        exact h
      · -- `A` a product, `¬ IP_q`: the product holds exactly off `⟨x, y⟩ ≡ 0`
        refine ⟨B, 1, fun x y h => (e x y).mpr ((hf x y).mpr ?_), Or.inl fun x y =>
          (not_congr (e x y)).trans ((not_congr (hf x y)).trans not_not)⟩
        rw [h1q] at h
        intro hip
        unfold IPq at hip
        rw [hip] at h
        exact absurd h (by norm_num)
    · have e : ∀ x y, (∀ p ∈ m.primeFactors, ((L x y : ℤ) : ZMod (p ^ m.factorization p)) ∈ B p) ↔
          ¬ modTop m Aset a (fun j => (g j).fires x y) := fun x y => by
        rw [← hB (L x y), Set.mem_compl_iff, hmod]
      rcases hf with hf | hf
      · -- `Aᶜ` a product, `IP_q`: the product holds exactly off `⟨x, y⟩ ≡ 0`
        refine ⟨B, 1, fun x y h => (e x y).mpr fun hm => ?_, Or.inl fun x y =>
          (not_congr (e x y)).trans (not_not.trans (hf x y))⟩
        have hip := (hf x y).mp hm
        unfold IPq at hip
        rw [h1q, hip] at h
        exact absurd h (by norm_num)
      · -- `Aᶜ` a product, `¬ IP_q`: the product holds exactly on `⟨x, y⟩ ≡ 0`
        refine ⟨B, 0, fun x y h => (e x y).mpr fun hm => (hf x y).mp hm ?_, Or.inr fun x y =>
          (not_congr (e x y)).trans (not_not.trans (hf x y))⟩
        rw [Nat.zero_mod] at h
        exact h
  obtain ⟨B, r, hr, hZ⟩ := hcase
  -- the covers
  have : NeZero c := ⟨by omega⟩
  have hcov := fun p (hp : p ∈ m.primeFactors) => cover_gen (m := m) a g p hp (B p)
  choose! 𝒥 lab φ hcard hval using hcov
  -- each cover is rarely nonzero
  set E : ℝ := Real.exp (-(k / (10 ^ 4 * (c : ℝ) ^ 2))) with hEdef
  have hrare : ∀ p ∈ m.primeFactors,
      ((univ.filter fun xy : BVec k × BVec k =>
        youngSum (𝒥 p) (lab p) (φ p xy.2) (supp xy.1) ≠ 0).card : ℝ) ≤
        6 * (c : ℝ) ^ 2 * E * 4 ^ k := by
    intro p hp
    have hcardR : ((𝒥 p).card : ℝ) ≤ Real.exp (ε * k) :=
      le_trans (by exact_mod_cast hcard p hp) hsD.le
    have h2 := two_sided q p c k (𝒥 p) (lab p) (φ p) r
      (fun Y ψ hY x hx => hk0 p hp k ((Finset.le_sup hp).trans hkK) _ (𝒥 p) (lab p) ψ hcardR Y r
        hY x hx)
      (fun x y hxy => by
        rw [hval p hp x y, ite_eq_left]
        exact hr x y hxy p hp)
    have h3 := card_not_generic k c (by omega) (𝒥 p) (lab p)
    have h4 : ((c : ℝ) * (𝒥 p).card) ^ 2 ≤ (c : ℝ) ^ 2 * Real.exp (2 * ε * k) := by
      rw [mul_pow, show 2 * ε * k = ε * k + ε * k by ring, Real.exp_add]
      have h0 : (0 : ℝ) ≤ (𝒥 p).card := Nat.cast_nonneg _
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have h5 : Real.exp (2 * ε * k) * Real.exp (-(k / (5000 * (c : ℝ) ^ 2))) ≤ E := by
      rw [← Real.exp_add, hEdef, Real.exp_le_exp]
      have h2e := two_eps_le c q (by omega) (by omega)
      have hk0' : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have : 2 * ε * k ≤ k / (10 ^ 4 * (c : ℝ) ^ 2) := by
        rw [hεdef, div_eq_mul_one_div]
        nlinarith
      have e2 : (k : ℝ) / (5000 * (c : ℝ) ^ 2) = 2 * (k / (10 ^ 4 * (c : ℝ) ^ 2)) := by
        field_simp
        ring
      linarith
    calc ((univ.filter fun xy : BVec k × BVec k =>
          youngSum (𝒥 p) (lab p) (φ p xy.2) (supp xy.1) ≠ 0).card : ℝ)
        ≤ ((univ.filter fun YX : Finset (Fin k) × Finset (Fin k) =>
          ¬ Generic (𝒥 p) (lab p) YX.1 YX.2).card : ℝ) := by exact_mod_cast h2
      _ ≤ 6 * ((c : ℝ) * (𝒥 p).card) ^ 2 * Real.exp (-(k / (5000 * c ^ 2))) * 4 ^ k := h3
      _ ≤ 6 * ((c : ℝ) ^ 2 * Real.exp (2 * ε * k)) * Real.exp (-(k / (5000 * c ^ 2))) * 4 ^ k := by
          gcongr
      _ = 6 * (c : ℝ) ^ 2 * (Real.exp (2 * ε * k) * Real.exp (-(k / (5000 * c ^ 2)))) * 4 ^ k := by
          ring
      _ ≤ 6 * (c : ℝ) ^ 2 * E * 4 ^ k := by gcongr
  -- the set where the product fails is covered by the supports
  have hcover : (univ.filter fun xy : BVec k × BVec k =>
        ¬ ∀ p ∈ m.primeFactors, ((L xy.1 xy.2 : ℤ) : ZMod (p ^ m.factorization p)) ∈ B p) ⊆
      m.primeFactors.biUnion fun p => univ.filter fun xy : BVec k × BVec k =>
        youngSum (𝒥 p) (lab p) (φ p xy.2) (supp xy.1) ≠ 0 := by
    intro xy hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy
    push Not at hxy
    obtain ⟨p, hp, hnd⟩ := hxy
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨p, hp, ?_⟩
    have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    rw [hval p hp, ite_eq_right hnd]
    exact one_ne_zero
  have hupper : ((univ.filter fun xy : BVec k × BVec k =>
        ¬ ∀ p ∈ m.primeFactors, ((L xy.1 xy.2 : ℤ) : ZMod (p ^ m.factorization p)) ∈ B p).card :
          ℝ) ≤ m.primeFactors.card * (6 * (c : ℝ) ^ 2 * E * 4 ^ k) := by
    calc ((univ.filter fun xy : BVec k × BVec k =>
          ¬ ∀ p ∈ m.primeFactors, ((L xy.1 xy.2 : ℤ) : ZMod (p ^ m.factorization p)) ∈ B p).card :
            ℝ)
        ≤ ∑ p ∈ m.primeFactors, ((univ.filter fun xy : BVec k × BVec k =>
          youngSum (𝒥 p) (lab p) (φ p xy.2) (supp xy.1) ≠ 0).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ m.primeFactors, 6 * (c : ℝ) ^ 2 * E * 4 ^ k := Finset.sum_le_sum hrare
      _ = m.primeFactors.card * (6 * (c : ℝ) ^ 2 * E * 4 ^ k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  -- the set has constant density
  have hlower : (4 : ℝ) ^ k ≤
      ((univ.filter fun xy : BVec k × BVec k =>
        ¬ ∀ p ∈ m.primeFactors, ((L xy.1 xy.2 : ℤ) : ZMod (p ^ m.factorization p)) ∈ B p).card :
          ℝ) * 4 ^ (q - 1) := by
    have h4 : (4 : ℕ) ≤ 4 ^ (q - 1) := by
      calc (4 : ℕ) = 4 ^ 1 := by norm_num
        _ ≤ 4 ^ (q - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rcases hZ with hZ | hZ
    · have heq : (univ.filter fun xy : BVec k × BVec k =>
            ¬ ∀ p ∈ m.primeFactors, ((L xy.1 xy.2 : ℤ) : ZMod (p ^ m.factorization p)) ∈ B p) =
          univ.filter fun xy : BVec k × BVec k => ip xy.1 xy.2 % q = 0 := by
        ext xy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hZ xy.1 xy.2
      rw [heq, card_ip_filter k q (fun n => n % q = 0)]
      exact_mod_cast density_zero k q hq hkq
    · have heq : (univ.filter fun xy : BVec k × BVec k =>
            ¬ ∀ p ∈ m.primeFactors, ((L xy.1 xy.2 : ℤ) : ZMod (p ^ m.factorization p)) ∈ B p) =
          univ.filter fun xy : BVec k × BVec k => ip xy.1 xy.2 % q ≠ 0 := by
        ext xy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hZ xy.1 xy.2
      rw [heq, card_ip_filter k q (fun n => n % q ≠ 0)]
      have := density_ne_zero k q hq (by omega)
      have h' := Nat.mul_le_mul_left
        (univ.filter fun XY : Finset (Fin k) × Finset (Fin k) => (XY.1 ∩ XY.2).card % q ≠ 0).card h4
      exact_mod_cast this.trans h'
  -- contradiction with the choice of `k₁`
  have hcomb : (1 : ℝ) ≤ A * E := by
    have h4k : (0 : ℝ) < 4 ^ k := by positivity
    have := hlower.trans (mul_le_mul_of_nonneg_right hupper (by positivity))
    rw [hAdef]
    nlinarith
  have hlogk : 10 ^ 4 * (c : ℝ) ^ 2 * Real.log A < k := by
    have := Nat.le_ceil (10 ^ 4 * (c : ℝ) ^ 2 * Real.log A)
    have hk' : ((⌈10 ^ 4 * (c : ℝ) ^ 2 * Real.log A⌉₊ + 1 : ℕ) : ℝ) ≤ k := by
      exact_mod_cast hklog
    push_cast at hk'
    linarith
  have hAE : A * E < 1 := by
    rw [hEdef, ← Real.exp_log (by linarith : (0 : ℝ) < A), ← Real.exp_add]
    have hpos : (0 : ℝ) < 10 ^ 4 * (c : ℝ) ^ 2 := by positivity
    have : Real.log A < k / (10 ^ 4 * (c : ℝ) ^ 2) := by
      rw [lt_div_iff₀ hpos]
      linarith
    calc Real.exp (Real.log A + -(k / (10 ^ 4 * (c : ℝ) ^ 2))) < Real.exp 0 :=
          Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  linarith

/-! ## Theorem 3.3 is the case `A = {0}` or `A = ℤ_m ∖ {0}` -/

theorem isCRTProduct_zero {m : ℕ} (hm : m ≠ 0) : IsCRTProduct m {0} := by
  refine ⟨fun _ => {0}, fun L => ?_⟩
  rw [Set.mem_singleton_iff, ZMod.intCast_zmod_eq_zero_iff_dvd, int_dvd_iff_primePow m hm]
  refine forall₂_congr fun p _ => ?_
  simp only [Set.mem_singleton_iff]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem M_thm_of_prod (h : M_thm_prod) : M_thm := by
  intro q m w hq hm hcop hw
  obtain ⟨k₁, hk₁⟩ := h q m w hq hm hcop hw
  refine ⟨k₁, fun k s hk hcomp => ?_⟩
  obtain ⟨a, A, g, hA, hf⟩ := hcomp
  have hprod : IsCRTProduct m A ∨ IsCRTProduct m Aᶜ := by
    rcases hA with rfl | rfl
    · exact Or.inl (isCRTProduct_zero (by omega))
    · exact Or.inr (by rw [compl_compl]; exact isCRTProduct_zero (by omega))
  exact hk₁ k s A hk hprod ⟨a, g, hf⟩

/-! ## Accepting sets `{b}` and `ℤ_m ∖ {b}` -/

theorem isCRTProduct_singleton {m : ℕ} (hm : m ≠ 0) (b : ZMod m) : IsCRTProduct m {b} := by
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective b
  refine ⟨fun p => {((z : ℤ) : ZMod (p ^ m.factorization p))}, fun L => ?_⟩
  rw [Set.mem_singleton_iff, ← hz, ← sub_eq_zero, ← Int.cast_sub,
    ZMod.intCast_zmod_eq_zero_iff_dvd, int_dvd_iff_primePow m hm]
  refine forall₂_congr fun p _ => ?_
  simp only [Set.mem_singleton_iff]
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- **Accepting sets `{b}` and `ℤ_m ∖ {b}` with `s + 1`.** Under the hypotheses of Theorem 3.3 there is
`k₁` such that for `k ≥ k₁` every `MOD_m ∘ SYM_w` circuit of size `s` with accepting set `{b}` or
`ℤ_m ∖ {b}` computing `IP_q` or `¬ IP_q` satisfies `s + 1 ≥ exp(ε(c, q) k / D)`. This improves the
`s + 2` of `M_rem_accept_single`. -/
theorem M_thm_singleton (q m w : ℕ) (hq : 2 ≤ q) (hm : 2 ≤ m) (hcop : Nat.Coprime m q)
    (hw : 1 ≤ w) : ∃ k₁ : ℕ, ∀ (k s : ℕ) (b : ZMod m) (A : Set (ZMod m)), k₁ ≤ k →
      (A = {b} ∨ A = {b}ᶜ) → ModSymComputesIPqAcc q m w k s A →
      Real.exp (epsM ((2 * w + 1) ^ Dm m) q * k / Dm m) ≤ (s : ℝ) + 1 := by
  obtain ⟨k₁, hk₁⟩ := M_thm_prod_holds q m w hq hm hcop hw
  refine ⟨k₁, fun k s b A hk hA hcomp => hk₁ k s A hk ?_ hcomp⟩
  rcases hA with rfl | rfl
  · exact Or.inl (isCRTProduct_singleton (by omega) b)
  · exact Or.inr (by rw [compl_compl]; exact isCRTProduct_singleton (by omega) b)

end MAcc

end EpRigidity
