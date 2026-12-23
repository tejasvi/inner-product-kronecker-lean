import EpRigidity.F82.R1.C75Main
import Mathlib.RingTheory.Int.Basic

/-!
# Lucas polynomials as AND gates, and the Chinese remainder combination (proof of Proposition 7.3)

Section 7, proof of Proposition 7.3: "Let `w = ∑_i z_i` with `z_i = x_i ∧ y_i`. ... By Lucas's theorem, as in
the proof of Lemma 6.5(b), `[w ≡ 0 (mod p^a)] = ∏_{t<a}(1 - e_{p^t}(z)^{p-1})` over `𝔽_p`, a polynomial of
degree `p^a - 1 ≤ q - 1` in `z`. After multilinearization its monomials are ANDs of at most `2(q-1)` input
bits, and at most `(k+1)^{q-1}` monomials occur for all `p ∣ q` together."

* `lucas_coeffs`: the record's Lucas polynomial `ThmM.pp_poly` for `[p^e ∤ w]` (multilinear, of degree
  `≤ p^e - 1`), written as integer multiplicities of the AND gates `⋀_{i ∈ T} z_i` over the sets `T` with
  `|T| ≤ D` (`smallSets k D`, at most `(k+1)^D` of them by the record's `card_small_subsets`).
* `crt_comb`: if every prime factor of `q` divides `m` and `N_p ≡ [p^{v_p(q)} ∤ w] (mod p)` for `p ∣ q`, then
  `m ∣ ∑_{p ∣ q} (m/p) N_p` iff `q ∣ w`.  This is the Chinese-remainder step of the proof, with the
  multiplier `m/p` (= `p^{e-1}` times a unit modulo `p^e`, `p^e ∥ m`, and `≡ 0` modulo the other prime powers)
  in place of the idempotents `M_i`, so that the accepting set is `{0}` (Remark 7.4, via Remark 3.4(a)).
-/

namespace EpRigidity.R1

open Finset

/-- The subsets of `Fin k` with at most `D` elements. -/
def smallSets (k D : ℕ) : Finset (Finset (Fin k)) := univ.filter fun T => T.card ≤ D

theorem card_smallSets (k D : ℕ) : (smallSets k D).card ≤ (k + 1) ^ D := card_small_subsets k D

theorem mem_smallSets {k D : ℕ} {T : Finset (Fin k)} : T ∈ smallSets k D ↔ T.card ≤ D := by
  rw [smallSets, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem mlMono_support_eq {k : ℕ} {μ : Fin k →₀ ℕ} (hμ : ∀ j, μ j ≤ 1) : mlMono μ.support = μ := by
  ext j
  rw [mlMono_apply]
  by_cases hj : j ∈ μ.support
  · rw [ite_eq_left hj]
    exact (le_antisymm (hμ j) (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj))).symm
  · rw [ite_eq_right hj]
    exact (Finsupp.notMem_support_iff.mp hj).symm

/-- **The Lucas polynomial of `[p^e ∤ w]`**, `w = ∑ z_i`, as integer multiplicities of the AND gates
`⋀_{i ∈ T} z_i`, `|T| ≤ D`, for `p^e - 1 ≤ D`. -/
theorem lucas_coeffs (p : ℕ) [Fact p.Prime] (e k D : ℕ) (hD : p ^ e - 1 ≤ D) :
    ∃ c : Finset (Fin k) → ℤ, ∀ z : Fin k → Fin 2,
      ((∑ T ∈ smallSets k D, c T * (if ∀ i ∈ T, z i = 1 then 1 else 0) : ℤ) : ZMod p) =
        if p ^ e ∣ ∑ i, (z i : ℕ) then 0 else 1 := by
  classical
  obtain ⟨P, hPd, hml, -, hPv⟩ := ThmM.pp_poly (p := p) (s := k) e (fun _ => 1)
  refine ⟨fun T => ((P.coeff (mlMono T)).val : ℤ), fun z => ?_⟩
  -- the value of `P` at `z`
  have hv : MvPolynomial.eval (fun j => ((z j : ℕ) : ZMod p)) P =
      if p ^ e ∣ ∑ i, (z i : ℕ) then 0 else 1 := by
    have h1 := hPv z
    have hiff : ((p ^ e : ℕ) : ℤ) ∣ ∑ j, 1 * ((z j : ℕ) : ℤ) ↔ p ^ e ∣ ∑ i, (z i : ℕ) := by
      simp only [one_mul]
      rw [← Nat.cast_sum]
      exact Int.natCast_dvd_natCast
    rw [show (fun j => ((z j : ℕ) : ZMod p)) = ThmM.pt01 z from rfl, h1]
    by_cases hd : p ^ e ∣ ∑ i, (z i : ℕ)
    · rw [ite_eq_left (hiff.mpr hd), ite_eq_left hd]
    · rw [ite_eq_right (fun h => hd (hiff.mp h)), ite_eq_right hd]
  rw [← hv, ThmM.eval_multilinear P hml z, Int.cast_sum]
  -- the terms
  have hterm : ∀ T : Finset (Fin k),
      ((((P.coeff (mlMono T)).val : ℤ) * (if ∀ i ∈ T, z i = 1 then (1:ℤ) else 0) : ℤ) : ZMod p) =
        P.coeff (mlMono T) * (if ∀ i ∈ T, z i = 1 then 1 else 0) := by
    intro T
    by_cases hT : ∀ i ∈ T, z i = 1
    · rw [ite_eq_left hT, ite_eq_left hT, mul_one, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val]
    · rw [ite_eq_right hT, ite_eq_right hT, mul_zero, mul_zero, Int.cast_zero]
  rw [Finset.sum_congr rfl fun T _ => hterm T]
  -- only the sets `T` with `mlMono T ∈ P.support` contribute
  have hsub : (smallSets k D).filter (fun T => mlMono T ∈ P.support) ⊆ smallSets k D :=
    Finset.filter_subset _ _
  have hfilt : ∑ T ∈ smallSets k D, P.coeff (mlMono T) * (if ∀ i ∈ T, z i = 1 then 1 else 0) =
      ∑ T ∈ (smallSets k D).filter (fun T => mlMono T ∈ P.support),
        P.coeff (mlMono T) * (if ∀ i ∈ T, z i = 1 then 1 else 0) := by
    refine (Finset.sum_subset hsub ?_).symm
    intro T hT2 hT1
    have hT : mlMono T ∉ P.support := fun h => hT1 (Finset.mem_filter.mpr ⟨hT2, h⟩)
    rw [MvPolynomial.notMem_support_iff.mp hT, zero_mul]
  rw [hfilt]
  -- and they correspond to the monomials of `P`
  refine Finset.sum_nbij' (fun T => mlMono T) (fun μ => μ.support) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    exact (Finset.mem_filter.mp hT).2
  · intro μ hμ
    refine Finset.mem_filter.mpr ⟨mem_smallSets.mpr ?_, ?_⟩
    · calc μ.support.card = ∑ j ∈ μ.support, 1 := by simp
        _ ≤ ∑ j ∈ μ.support, μ j := Finset.sum_le_sum fun j hj =>
            Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
        _ = μ.sum (fun _ e => e) := rfl
        _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hμ
        _ ≤ p ^ e - 1 := hPd
        _ ≤ D := hD
    · rw [mlMono_support_eq (hml μ hμ)]
      exact hμ
  · intro T _
    exact mlMono_support T
  · intro μ hμ
    exact mlMono_support_eq (hml μ hμ)
  · intro T _
    rw [mlMono_support T]

/-- `q ∣ w` as soon as `p^{v_p(q)} ∣ w` for every prime `p ∣ q`. -/
theorem dvd_of_ordProj_dvd {q w : ℕ} (hq : q ≠ 0)
    (h : ∀ p ∈ q.primeFactors, p ^ q.factorization p ∣ w) : q ∣ w := by
  by_cases hw : w = 0
  · rw [hw]
    exact dvd_zero q
  · rw [← Nat.factorization_le_iff_dvd hq hw, Finsupp.le_def]
    intro p
    by_cases hp : p ∈ q.primeFactors
    · exact (Nat.Prime.pow_dvd_iff_le_factorization (Nat.prime_of_mem_primeFactors hp) hw).mp (h p hp)
    · have h0 : q.factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
        exact hp
      rw [h0]
      exact Nat.zero_le _

/-- **The Chinese remainder combination.**  If every prime factor of `q` divides `m` and
`N_p ≡ [p^{v_p(q)} ∤ w] (mod p)` for every prime `p ∣ q`, then `m ∣ ∑_{p ∣ q} (m/p) N_p` iff `q ∣ w`. -/
theorem crt_comb {m q w : ℕ} (hm : m ≠ 0) (hq : q ≠ 0) (hqm : ∀ p ∈ q.primeFactors, p ∣ m)
    (N : ℕ → ℤ)
    (hN : ∀ p ∈ q.primeFactors, ((N p : ℤ) : ZMod p) = if p ^ q.factorization p ∣ w then 0 else 1) :
    (m : ℤ) ∣ ∑ p ∈ q.primeFactors, ((m / p : ℕ) : ℤ) * N p ↔ q ∣ w := by
  constructor
  · intro hdvd
    apply dvd_of_ordProj_dvd hq
    intro p₀ hp₀
    by_contra hnd
    have hp₀pr : p₀.Prime := Nat.prime_of_mem_primeFactors hp₀
    have : Fact p₀.Prime := ⟨hp₀pr⟩
    have hN1 : ((N p₀ : ℤ) : ZMod p₀) = 1 := by
      rw [hN p₀ hp₀, ite_eq_right hnd]
    have hNnd : ¬ (p₀ : ℤ) ∣ N p₀ := by
      intro h
      rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h] at hN1
      exact zero_ne_one hN1
    -- `m = p₀^e u` with `e = v_{p₀}(m) ≥ 1` and `p₀ ∤ u`
    have hp₀m : p₀ ∣ m := hqm p₀ hp₀
    obtain ⟨e, he⟩ : ∃ e, e = m.factorization p₀ := ⟨_, rfl⟩
    have he1 : 1 ≤ e := by
      rw [he]
      exact hp₀pr.factorization_pos_of_dvd hm hp₀m
    obtain ⟨u, hu⟩ : ∃ u, u = m / p₀ ^ e := ⟨_, rfl⟩
    have hmu : m = p₀ ^ e * u := by
      rw [hu, he]
      exact (Nat.ordProj_mul_ordCompl_eq_self m p₀).symm
    have hu_nd : ¬ p₀ ∣ u := by
      rw [hu, he]
      exact Nat.not_dvd_ordCompl hp₀pr hm
    -- `p₀^e` divides the terms of the other primes
    have hrest : ((p₀ ^ e : ℕ) : ℤ) ∣ ∑ p ∈ q.primeFactors.erase p₀, ((m / p : ℕ) : ℤ) * N p := by
      refine Finset.dvd_sum fun p hp => ?_
      obtain ⟨hne, hpq⟩ := Finset.mem_erase.mp hp
      have hppr : p.Prime := Nat.prime_of_mem_primeFactors hpq
      have hcop : Nat.Coprime (p₀ ^ e) p :=
        Nat.Coprime.pow_left e ((Nat.coprime_primes hp₀pr hppr).mpr (Ne.symm hne))
      have h1 : p₀ ^ e ∣ m / p * p := by
        rw [Nat.div_mul_cancel (hqm p hpq), hmu]
        exact Dvd.intro u rfl
      have h2 : p₀ ^ e ∣ m / p := hcop.dvd_of_dvd_mul_right h1
      exact Dvd.dvd.mul_right (Int.natCast_dvd_natCast.mpr h2) _
    have hall : ((p₀ ^ e : ℕ) : ℤ) ∣ ∑ p ∈ q.primeFactors, ((m / p : ℕ) : ℤ) * N p := by
      refine (Int.natCast_dvd_natCast.mpr ?_).trans hdvd
      rw [hmu]
      exact Dvd.intro u rfl
    rw [← Finset.add_sum_erase _ _ hp₀] at hall
    have hmain : ((p₀ ^ e : ℕ) : ℤ) ∣ ((m / p₀ : ℕ) : ℤ) * N p₀ := (dvd_add_left hrest).mp hall
    -- `m / p₀ = p₀^{e-1} u`
    have hpow : p₀ ^ e = p₀ * p₀ ^ (e - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have hmp : m / p₀ = p₀ ^ (e - 1) * u := by
      rw [hmu, hpow, mul_assoc, Nat.mul_div_cancel_left _ hp₀pr.pos]
    rw [hmp] at hmain
    have hpe : ((p₀ ^ e : ℕ) : ℤ) = ((p₀ ^ (e - 1) : ℕ) : ℤ) * (p₀ : ℤ) := by
      rw [hpow, Nat.cast_mul, mul_comm]
    rw [hpe, Nat.cast_mul, mul_assoc] at hmain
    have hne0 : ((p₀ ^ (e - 1) : ℕ) : ℤ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero _ hp₀pr.ne_zero)
    have h3 : (p₀ : ℤ) ∣ (u : ℤ) * N p₀ := (mul_dvd_mul_iff_left hne0).mp hmain
    rcases Int.Prime.dvd_mul' hp₀pr h3 with h4 | h4
    · exact hu_nd (Int.natCast_dvd_natCast.mp h4)
    · exact hNnd h4
  · intro hqw
    refine Finset.dvd_sum fun p hp => ?_
    have hpw : p ^ q.factorization p ∣ w := (Nat.ordProj_dvd q p).trans hqw
    have h0 : ((N p : ℤ) : ZMod p) = 0 := by
      rw [hN p hp, ite_eq_left hpw]
    have hpN : (p : ℤ) ∣ N p := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    have hmp : (m : ℤ) = ((m / p : ℕ) : ℤ) * (p : ℤ) := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel (hqm p hp)]
    rw [hmp]
    exact mul_dvd_mul_left _ hpN

end EpRigidity.R1
