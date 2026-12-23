import EpRigidity.MoCyc.Select
import EpRigidity.MoCyc.Period
import EpRigidity.Proofs.V4.MoFinal

/-!
# Theorem 3.44 (cyclic intervals): the proof

`Mo_thm_cyclic_n0_holds` proves `Mo_thm_cyclic_n0` along the paper's proof:

* the least period `q* ∣ q` of `R`, with `q* > 1`, `gcd(q*, 6) = 1` and `MOD_q^R = MOD_{q*}^{R*}` (the opening
  paragraph of the paper's proof, before Step 0; `exists_min_period`, `mem_iff_mem_image`);
* `ℓ = ⌊(⌊√n⌋ − 1)/2⌋` signed sets of visible weight, pairwise orthogonal for the quadratic part
  (Step 2, `exists_signed_sets`);
* a class `ω ≢ 0 (mod q*)` holding `n' ≥ ℓ/(q* − 1)` of the weights (Step 3, `exists_class`), a shift `η₀`
  with `R' = {τ : ωτ + η₀ ∈ R*}` nonempty and proper (`exists_shift`), and a base point `u` with
  `|u| ≡ η₀ (mod q*)`. Unlike the paper, which applies Step 1 to all `ℓ` signed sets and then fixes `z_ρ = 0`
  for the unselected ones, `u` is built from the selected signed sets only (`1` on their coordinates of sign
  `−1` and on `N` coordinates outside their supports), and Step 1 is applied to them alone; the circuits
  agree;
* the restriction to the `n'` selected signed sets (Step 1, `restrict`): a `MOD_2 ∘ MOD_3` circuit of size
  `s + 1` with accepting set `{0}` or `ℤ₂ ∖ {0}` computing `MOD_{q*}^{R'}` on `{0,1}^{n'}`;
* Theorem 3.40 at `(2, 3, q*)` with the threshold `N q* ≤ n₀ ≤ n'`, and `ε(2, 3, q*) ≥ ε(2, 3, q)`.

`Mo_thm_cyclic_holds` takes the thresholds from `Mo_thm_holds`.
-/

open Finset

namespace EpRigidity
namespace MoCyc

theorem Dm_two : Dm 2 = 1 := by
  simp [Dm, Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.factorization_self Nat.prime_two]

theorem epsMo_nonneg (q : ℕ) : 0 ≤ epsMo 3 q 3 := by
  unfold epsMo
  positivity

theorem epsMo_anti {q q' : ℕ} (hq : 0 < q) (hle : q ≤ q') : epsMo 3 q' 3 ≤ epsMo 3 q 3 := by
  unfold epsMo
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hle' : (q : ℝ) ≤ q' := by exact_mod_cast hle
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  gcongr

/-- **Theorem 3.44** (cyclic intervals), with the paper's threshold. -/
theorem Mo_thm_cyclic_n0_holds : Mo_thm_cyclic_n0 := by
  intro q N hq2 hcop hN n s R hRne hRne' hsqrt hcirc
  obtain ⟨a₀, a, w, B, hC⟩ := hcirc
  have hq0 : 0 < q := by omega
  have : NeZero q := ⟨by omega⟩
  -- the least period `q*` of `R`
  obtain ⟨qs, hqsd, hqs0, hper, hmin⟩ := exists_min_period hq0 R
  have : NeZero qs := ⟨by omega⟩
  have hqs1 : 1 < qs := by
    by_contra hle
    have h1 : qs = 1 := by omega
    rw [h1] at hper
    apply hRne'
    ext t
    simp only [Set.mem_univ, iff_true]
    obtain ⟨t0, ht0⟩ := hRne
    have h := (hper.add_mul t0 (t - t0).val).mp ht0
    have e : t0 + (((t - t0).val * 1 : ℕ) : ZMod q) = t := by
      rw [mul_one, ZMod.natCast_zmod_val]
      ring
    rwa [e] at h
  have hqs_le : qs ≤ q := Nat.le_of_dvd hq0 hqsd
  have hcop6 : Nat.Coprime qs 6 := Nat.Coprime.coprime_dvd_left hqsd hcop
  have h3 : ¬ 3 ∣ qs := fun h => by
    have hc3 : Nat.Coprime qs 3 := Nat.Coprime.coprime_dvd_right (by norm_num) hcop6
    exact absurd (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.symm hc3) h) (by norm_num)
  set Rs : Set (ZMod qs) := (fun x : ZMod q => (ZMod.cast x : ZMod qs)) '' R with hRs
  -- the threshold
  set n₀ := max 1 ((q.divisors.filter (1 < ·)).sup N) with hn₀
  have hn₀1 : 1 ≤ n₀ := le_max_left _ _
  have hmemdiv : qs ∈ q.divisors.filter (1 < ·) :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hqsd, by omega⟩, hqs1⟩
  have hNle : N qs ≤ n₀ := (Finset.le_sup (f := N) hmemdiv).trans (le_max_right _ _)
  -- real estimates on `n`
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hn₀R : (1 : ℝ) ≤ n₀ := by exact_mod_cast hn₀1
  have hsq : 2 * (q : ℝ) + 1 ≤ Real.sqrt n := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ q - 1) (by linarith : (0 : ℝ) ≤ n₀ - 1)]
  have hnR : (2 * (q : ℝ) + 1) ^ 2 ≤ n := by
    have h1 := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 2 * q + 1) hsq 2
    rwa [Real.sq_sqrt (Nat.cast_nonneg n)] at h1
  have hnq : (2 * q + 1) ^ 2 ≤ n := by exact_mod_cast hnR
  have hn4q : 4 * q + 1 ≤ n := by
    have e : (2 * q + 1) ^ 2 = 4 * (q * q) + 4 * q + 1 := by ring
    omega
  -- the signed sets
  set m := Nat.sqrt n with hm
  set ℓ := (m - 1) / 2 with hℓ
  have hmn : m * m ≤ n := Nat.sqrt_le n
  have hcond : ∀ j < ℓ, (2 * j + 1) ^ 2 ≤ n := fun j hj => by
    have h1 : 2 * j + 1 ≤ m := by omega
    calc (2 * j + 1) ^ 2 = (2 * j + 1) * (2 * j + 1) := by ring
      _ ≤ m * m := Nat.mul_le_mul h1 h1
      _ ≤ n := hmn
  obtain ⟨v, hdisj, hcard, hwt, horth⟩ := exists_signed_sets qs (by omega) h3 a w B ℓ hcond
  -- pigeonhole over the weights
  have hf : ∀ ρ, ((wt3 (v ρ) : ℤ) : ZMod qs) ≠ 0 := fun ρ h0 =>
    hwt ρ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
  obtain ⟨ω, hω0, hωcard⟩ :=
    exists_class (by omega : 2 ≤ qs) (fun ρ => ((wt3 (v ρ) : ℤ) : ZMod qs)) hf
  set I := Finset.univ.filter fun ρ => ((wt3 (v ρ) : ℤ) : ZMod qs) = ω with hI
  set n' := I.card with hn'
  -- the shift
  have hgpos : 0 < Nat.gcd ω.val qs := Nat.gcd_pos_of_pos_right _ hqs0
  have hglt : Nat.gcd ω.val qs < qs := by
    have hv0 : ω.val ≠ 0 := fun h => hω0 ((ZMod.val_eq_zero ω).mp h)
    have hvlt : ω.val < qs := ZMod.val_lt ω
    have := Nat.gcd_le_left qs (Nat.pos_of_ne_zero hv0)
    omega
  have hnp : ¬ PerZ Rs (Nat.gcd ω.val qs) := fun hp => by
    have hpR := perZ_lift hq0 hqsd hper hp
    have := hmin _ ((Nat.gcd_dvd_right _ _).trans hqsd) hgpos hpR
    omega
  obtain ⟨η₀, hR'ne, hR'ne'⟩ := exists_shift hqs0 Rs ω hnp
  set R' : Set (ZMod qs) := {τ | ω * τ + η₀ ∈ Rs} with hR'
  -- the selected signed sets
  let e : Fin n' ≃ {x // x ∈ I} := I.equivFin.symm
  let v' : Fin n' → Fin n → ZMod 3 := fun k => v (e k).1
  have hv'disj : ∀ k k', k ≠ k' → ∀ i, v' k i = 0 ∨ v' k' i = 0 := fun k k' hkk' i =>
    hdisj _ _ (fun h => hkk' (e.injective (Subtype.ext h))) i
  have hv'orth : ∀ k k', k ≠ k' → bil a w B (v' k) (v' k') = 0 := fun k k' hkk' =>
    horth _ _ (fun h => hkk' (e.injective (Subtype.ext h)))
  have hv'wt : ∀ k, ((wt3 (v' k) : ℤ) : ZMod qs) = ω := fun k => (Finset.mem_filter.mp (e k).2).2
  -- the base point `u`
  set Supp := Finset.univ.filter fun i => ∃ k, v' k i ≠ 0 with hSupp
  set Neg := Finset.univ.filter fun i => ∃ k, v' k i = -1 with hNeg
  have hNegSupp : Neg ⊆ Supp := fun i hi => by
    obtain ⟨-, k, hk⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, by rw [hk]; decide⟩
  have hSuppAll : Supp ⊆ Finset.univ.filter fun i => ∃ ρ, v ρ i ≠ 0 := fun i hi => by
    obtain ⟨-, k, hk⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e k).1, hk⟩
  have hSuppcard : Supp.card ≤ ℓ * ℓ := (Finset.card_le_card hSuppAll).trans hcard
  set Free := Finset.univ \ Supp with hFree
  have hFreecard : Free.card = n - Supp.card := by
    rw [hFree, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin]
  set Nn := (η₀ - (Neg.card : ZMod qs)).val with hNn
  have hNnlt : Nn < qs := ZMod.val_lt _
  have h2l : 2 * ℓ ≤ m := by omega
  have h4l : 4 * (ℓ * ℓ) ≤ n := by
    have h1 := Nat.mul_le_mul h2l h2l
    have e1 : 2 * ℓ * (2 * ℓ) = 4 * (ℓ * ℓ) := by ring
    omega
  have hroom : Nn ≤ Free.card := by
    rw [hFreecard]
    omega
  obtain ⟨F', hF'sub, hF'card⟩ := Finset.exists_subset_card_eq hroom
  let u : BVec n := fun i => if i ∈ Neg ∪ F' then 1 else 0
  have hSF : SignedFamily u v' := by
    refine ⟨hv'disj, fun k i hk => ?_, fun k i hk => ?_⟩
    · have hiNeg : i ∉ Neg := by
        intro hi
        obtain ⟨-, k', hk'⟩ := Finset.mem_filter.mp hi
        by_cases hkk : k = k'
        · subst hkk
          rw [hk] at hk'
          exact absurd hk' (by decide)
        · rcases hv'disj k k' hkk i with h0 | h0
          · rw [hk] at h0
            exact absurd h0 (by decide)
          · rw [hk'] at h0
            exact absurd h0 (by decide)
      have hiF : i ∉ F' := fun hi => by
        have h1 := hF'sub hi
        rw [hFree, Finset.mem_sdiff] at h1
        exact h1.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, by rw [hk]; decide⟩)
      simp only [u]
      split_ifs with hi
      · exact absurd hi (by simp [hiNeg, hiF])
      · rfl
    · have hiNeg : i ∈ Neg := Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hk⟩
      simp only [u]
      split_ifs with hi
      · rfl
      · exact absurd (Finset.mem_union_left _ hiNeg) hi
  have hu : (((ThmM.supp u).card : ℕ) : ZMod qs) = η₀ := by
    have hsuppu : ThmM.supp u = Neg ∪ F' := by
      ext i
      simp only [ThmM.supp, Finset.mem_filter, Finset.mem_univ, true_and, u]
      split_ifs with hi
      · exact iff_of_true rfl hi
      · exact iff_of_false (by decide) hi
    have hdisjNF : Disjoint Neg F' := Finset.disjoint_of_subset_left hNegSupp
      (Finset.disjoint_of_subset_right hF'sub Finset.disjoint_sdiff)
    rw [hsuppu, Finset.card_union_of_disjoint hdisjNF, hF'card, Nat.cast_add, hNn,
      ZMod.natCast_zmod_val]
    ring
  -- the restricted circuit computes `MOD_{q*}^{R'}`
  obtain ⟨a', A', w', B', hA', hcomp⟩ := restrict a₀ a w B hSF hv'orth
  have hcirc' : ModModComputesModqR qs 2 3 n' (s + 1) R' := by
    refine ⟨a', A', w', B', hA', fun z => ?_⟩
    rw [hcomp z, hC (xz u v' z)]
    unfold modqR
    rw [mem_iff_mem_image hq0 hqsd hper, ZMod.cast_natCast hqsd]
    have hx : (((ThmM.supp (xz u v' z)).card : ℕ) : ZMod qs) =
        ω * (((ThmM.supp z).card : ℕ) : ZMod qs) + η₀ := by
      have h1 := congrArg (fun x : ℤ => (x : ZMod qs)) (card_xz hSF z)
      have h2 := congrArg (fun x : ℤ => (x : ZMod qs)) (card_supp_eq_sum z)
      simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast, hv'wt] at h1 h2
      rw [h1, hu, h2, Finset.mul_sum, add_comm]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hx]
    rfl
  -- `n' ≥ n₀ ≥ N q*`
  have hmR : Real.sqrt n < (m : ℝ) + 1 := Real.real_sqrt_lt_nat_sqrt_succ
  have h2lR : (m : ℝ) ≤ 2 * (ℓ : ℝ) + 2 := by
    have : m ≤ 2 * ℓ + 2 := by omega
    exact_mod_cast this
  have hqsR : (qs : ℝ) ≤ q := by exact_mod_cast hqs_le
  have hn'0 : (0 : ℝ) ≤ n' := Nat.cast_nonneg _
  have hq1 : (0 : ℝ) < 2 * ((q : ℝ) - 1) := by linarith
  have hn'R : (Real.sqrt n - 3) / (2 * ((q : ℝ) - 1)) ≤ n' := by
    rw [div_le_iff₀ hq1]
    have h1 : ((qs : ℝ) - 1) * n' ≤ ((q : ℝ) - 1) * n' :=
      mul_le_mul_of_nonneg_right (by linarith) hn'0
    nlinarith [hωcard]
  have hn₀le : (n₀ : ℝ) ≤ (Real.sqrt n - 3) / (2 * ((q : ℝ) - 1)) := by
    rw [le_div_iff₀ hq1]
    linarith
  have hNn' : N qs ≤ n' := by
    have : (N qs : ℝ) ≤ n' := by
      have h1 : (N qs : ℝ) ≤ n₀ := by exact_mod_cast hNle
      linarith
    exact_mod_cast this
  -- Theorem 3.40 at `(2, 3, q*)`
  have hth := hN qs (Nat.mem_divisors.mpr ⟨hqsd, by omega⟩) hqs1 n' (s + 1) R' hNn' hR'ne hR'ne'
    hcirc'
  rw [Dm_two] at hth ⊢
  simp only [pow_one, Nat.cast_one, div_one] at hth ⊢
  push_cast at hth
  have hc0 : (0 : ℝ) ≤ (Real.sqrt n - 3) / (2 * ((q : ℝ) - 1)) :=
    div_nonneg (by linarith) hq1.le
  calc Real.exp (epsMo 3 q 3 * (Real.sqrt n - 3) / (2 * ((q : ℝ) - 1)))
      ≤ Real.exp (epsMo 3 qs 3 * n') := by
        apply Real.exp_le_exp.mpr
        rw [mul_div_assoc]
        exact mul_le_mul (epsMo_anti hqs0 hqs_le) hn'R hc0 (epsMo_nonneg qs)
    _ ≤ (s : ℝ) + 1 + 1 := hth
    _ = (s : ℝ) + 2 := by ring

/-- **Theorem 3.44** (cyclic intervals), with an existential threshold. -/
theorem Mo_thm_cyclic_holds : Mo_thm_cyclic := by
  intro q hq2 hcop
  have hex : ∀ qs : ℕ, ∃ n₀ : ℕ, (2 ≤ qs ∧ Nat.Coprime qs 6) → MoThreshold23 qs n₀ := by
    intro qs
    by_cases h : 2 ≤ qs ∧ Nat.Coprime qs 6
    · obtain ⟨n₀, hn₀⟩ := Mo_thm_holds false qs 2 3 h.1 le_rfl (by norm_num) h.2
      exact ⟨n₀, fun _ => hn₀⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose N hN using hex
  refine ⟨max 1 ((q.divisors.filter (1 < ·)).sup N), le_max_left _ _, ?_⟩
  intro n s R hRne hRne' hsqrt hcirc
  refine Mo_thm_cyclic_n0_holds q N hq2 hcop (fun qs hqs hqs1 => hN qs ⟨hqs1, ?_⟩) n s R hRne
    hRne' hsqrt hcirc
  exact Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_divisors hqs) hcop

end MoCyc
end EpRigidity
