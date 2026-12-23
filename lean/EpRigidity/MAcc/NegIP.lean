import EpRigidity.MAcc.Statements
import EpRigidity.Proofs.M.OSL

/-!
# Remark 3.4(c): `¬ IP_q` with accepting set `{0}` without `gcd(m, q) = 1`

Let a `MOD_m ∘ SYM_w` circuit compute `¬ IP_q` with accepting set `{0}`, and let `L` be the input of
the top gate. For a prime `p ∣ m` with `p^e ∥ m`, the cover `F_p = [p^e ∤ L]` (Lemma 3.9) vanishes
wherever the circuit accepts, that is, wherever `⟨x, y⟩ ≢ 0 (mod q)`. If the `p`-free part `q_p` of
`q` is at least `2`, then `F_p` vanishes on the whole class `⟨x, y⟩ ≡ 1 (mod q_p)`, and `p ∤ q_p`. The
one-sided lemma (Theorem 3.14) with modulus `q_p`, in its two-sided form (Lemma 3.16, `two_sided`),
shows that `F_p` is nonzero only at non-generic pairs. The rejecting set `{⟨x, y⟩ ≡ 0 (mod q)}` has
density at least `4^{-(q-1)}` and is covered by the supports of the `F_p`. As in the proof of
Theorem 3.3 (`ThmM.M_thm_of_osl`, which this proof follows step by step), this forces
`s + 1 ≥ exp(εk/D)` with `ε = ε(c, q) ≤ ε(c, q_p)`.
-/

open Finset

namespace EpRigidity

namespace MAcc

open ThmM

theorem epsM_anti {c q q' : ℕ} (hc : 1 ≤ c) (hq' : 1 ≤ q') (hle : q' ≤ q) :
    epsM c q ≤ epsM c q' := by
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hq'R : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hC : (0 : ℝ) < C0 := by unfold C0; norm_num
  unfold epsM
  apply one_div_le_one_div_of_le (mul_pos (mul_pos hC (pow_pos hcR 8)) hq'R)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (mul_pos hC (pow_pos hcR 8)).le

open scoped Classical in
theorem M_rem_negIP_holds : M_rem_negIP := by
  intro q m w hq hm hw hqp
  have hosl : OSL := osl_holds
  have hD1 := Dm_pos m hm
  have hc3 : 3 ≤ (2 * w + 1) ^ Dm m :=
    le_trans (by omega) (Nat.le_self_pow (by omega) (2 * w + 1))
  have hqp_cop : ∀ p ∈ m.primeFactors, ¬ p ∣ q / p ^ q.factorization p := fun p hp =>
    (Nat.Prime.coprime_iff_not_dvd (Nat.prime_of_mem_primeFactors hp)).mp
      (Nat.coprime_ordCompl (Nat.prime_of_mem_primeFactors hp) (by omega))
  have hk0 : ∀ p ∈ m.primeFactors, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ (ι : Type) (𝒥 : Finset ι) (lab : ι → Fin k → Fin ((2 * w + 1) ^ Dm m))
        (φ : ι → (Fin ((2 * w + 1) ^ Dm m) → ℕ) → ZMod p),
        (𝒥.card : ℝ) ≤
          Real.exp (epsM ((2 * w + 1) ^ Dm m) (q / p ^ q.factorization p) * k) →
        ∀ (Y : Finset (Fin k)) (r : ℕ),
          (∀ u : Finset (Fin k), (u ∩ Y).card % (q / p ^ q.factorization p) =
              r % (q / p ^ q.factorization p) → youngSum 𝒥 lab φ u = 0) →
          ∀ x : Finset (Fin k), Generic 𝒥 lab Y x → youngSum 𝒥 lab φ x = 0 :=
    fun p hp => hosl _ p _ (Nat.prime_of_mem_primeFactors hp) (hqp p hp) (hqp_cop p hp)
      (by omega)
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
    fun k s hk hcomp => ?_⟩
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
  have hcast : ∀ x y, ((L x y : ℤ) : ZMod m) = 0 ↔ (m : ℤ) ∣ L x y := fun x y =>
    ZMod.intCast_zmod_eq_zero_iff_dvd _ _
  -- normal form: the circuit accepts exactly off `IP_q`
  have hacc : ∀ x y, (m : ℤ) ∣ L x y ↔ ¬ IPq q x y := by
    rcases hf with hf | hf
    · intro x y
      rw [← hcast, ← Set.mem_singleton_iff, ← hmod, hf]
    · intro x y
      have := hf x y
      rw [hmod, Set.mem_compl_iff, Set.mem_singleton_iff, hcast] at this
      exact (not_iff_comm.mp this).symm
  -- the covers
  have : NeZero c := ⟨by omega⟩
  have hcov := fun p (hp : p ∈ m.primeFactors) => cover (m := m) a g p hp
  choose! 𝒥 lab φ hcard hval using hcov
  -- each cover is rarely nonzero
  set E : ℝ := Real.exp (-(k / (10 ^ 4 * (c : ℝ) ^ 2))) with hEdef
  have hrare : ∀ p ∈ m.primeFactors,
      ((univ.filter fun xy : BVec k × BVec k =>
        youngSum (𝒥 p) (lab p) (φ p xy.2) (supp xy.1) ≠ 0).card : ℝ) ≤
        6 * (c : ℝ) ^ 2 * E * 4 ^ k := by
    intro p hp
    have hqp2 := hqp p hp
    have hcardR : ((𝒥 p).card : ℝ) ≤
        Real.exp (epsM c (q / p ^ q.factorization p) * k) := by
      refine le_trans (by exact_mod_cast hcard p hp) (le_trans hsD.le ?_)
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right
        (epsM_anti (by omega) (by omega) (Nat.div_le_self q _)) (Nat.cast_nonneg k)
    have hnot : ∀ x y : BVec k, ip x y % (q / p ^ q.factorization p) =
        1 % (q / p ^ q.factorization p) → ¬ IPq q x y := by
      intro x y hxy hip
      unfold IPq at hip
      have h1 : (q / p ^ q.factorization p) ∣ ip x y :=
        (Nat.ordCompl_dvd q p).trans (Nat.dvd_of_mod_eq_zero hip)
      have h2 := Nat.mod_eq_zero_of_dvd h1
      have h3 : 1 % (q / p ^ q.factorization p) = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h2, h3] at hxy
      omega
    have h2 := two_sided (q / p ^ q.factorization p) p c k (𝒥 p) (lab p) (φ p) 1
      (fun Y ψ hY x hx => hk0 p hp k ((Finset.le_sup hp).trans hkK) _ (𝒥 p) (lab p) ψ hcardR Y 1
        hY x hx)
      (fun x y hxy => by
        rw [hval p hp x y, ite_eq_left]
        exact (Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd m p)).trans
          ((hacc x y).mpr (hnot x y hxy)))
    have h3 := card_not_generic k c (by omega) (𝒥 p) (lab p)
    have h4 : ((c : ℝ) * (𝒥 p).card) ^ 2 ≤ (c : ℝ) ^ 2 * Real.exp (2 * ε * k) := by
      rw [mul_pow, show 2 * ε * k = ε * k + ε * k by ring, Real.exp_add]
      have h0 : (0 : ℝ) ≤ (𝒥 p).card := Nat.cast_nonneg _
      have hcardε : ((𝒥 p).card : ℝ) ≤ Real.exp (ε * k) :=
        le_trans (by exact_mod_cast hcard p hp) hsD.le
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
  -- the set where the top sum is nonzero mod `m` is covered by the supports
  have hcover : (univ.filter fun xy : BVec k × BVec k => ¬ (m : ℤ) ∣ L xy.1 xy.2) ⊆
      m.primeFactors.biUnion fun p => univ.filter fun xy : BVec k × BVec k =>
        youngSum (𝒥 p) (lab p) (φ p xy.2) (supp xy.1) ≠ 0 := by
    intro xy hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy
    rw [int_dvd_iff_primePow m (by omega)] at hxy
    push Not at hxy
    obtain ⟨p, hp, hnd⟩ := hxy
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨p, hp, ?_⟩
    have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    rw [hval p hp, ite_eq_right hnd]
    exact one_ne_zero
  have hupper : ((univ.filter fun xy : BVec k × BVec k => ¬ (m : ℤ) ∣ L xy.1 xy.2).card : ℝ) ≤
      m.primeFactors.card * (6 * (c : ℝ) ^ 2 * E * 4 ^ k) := by
    calc ((univ.filter fun xy : BVec k × BVec k => ¬ (m : ℤ) ∣ L xy.1 xy.2).card : ℝ)
        ≤ ∑ p ∈ m.primeFactors, ((univ.filter fun xy : BVec k × BVec k =>
          youngSum (𝒥 p) (lab p) (φ p xy.2) (supp xy.1) ≠ 0).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ m.primeFactors, 6 * (c : ℝ) ^ 2 * E * 4 ^ k := Finset.sum_le_sum hrare
      _ = m.primeFactors.card * (6 * (c : ℝ) ^ 2 * E * 4 ^ k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  -- the rejecting set is the level set `⟨x, y⟩ ≡ 0 (mod q)`, of constant density
  have hlower : (4 : ℝ) ^ k ≤
      ((univ.filter fun xy : BVec k × BVec k => ¬ (m : ℤ) ∣ L xy.1 xy.2).card : ℝ) *
        4 ^ (q - 1) := by
    have heq : (univ.filter fun xy : BVec k × BVec k => ¬ (m : ℤ) ∣ L xy.1 xy.2) =
        univ.filter fun xy : BVec k × BVec k => ip xy.1 xy.2 % q = 0 := by
      ext xy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hacc, not_not]
      rfl
    rw [heq, card_ip_filter k q (fun n => n % q = 0)]
    exact_mod_cast density_zero k q hq hkq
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

end MAcc

end EpRigidity
