import EpRigidity.F82.R1.Approx3
import EpRigidity.F82.R1.SingleTest
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# The rank lower bound for one circuit (proof of Theorem 7.1, all paragraphs but the conclusion)

`circuit_core`: a `MOD_m^A ∘ AC⁰_d ∘ 𝒢` circuit `C` computing `f_r` on valid encodings, with an elimination
sequence `L` for `A` of length `≤ R`, gives a prime `p ∣ m` such that
`(1/7) √(16 log₂ N) < log₂ (r 2^T ((S'+1)^{p^e-1} rGate^{p^e-1} r + 1)^T)`, `N = r^h`, `T = T71 r R`.

The steps are those of the proof of Theorem 7.1 (the differences from the written proof are listed in
Main2.lean): the single-prime test (`single_prime_test`), the
approximation `C̃` over `𝔽_p` (`test_approx`, packaged as `TestSpec`), the gap of the marking rates
(`count_transfer`, `gap_arith`), the amplification over `ℤ_r^h` (`amplify`) over an algebraic closure `K` of
`𝔽_p` (which contains a primitive `r`-th root of unity since `p ≠ r`), and Williams' Theorem 1
(`W_thm1_Zr`) with `A = 16`.  The constants: `σ₀ = (2r+1)^{1-R}`, `ε = σ₀/(8r)`, `δ = σ₀/(4r)`,
`T = ⌈2^{16} r/δ²⌉`, and the per-gate error `ε/max(1, S')`.
-/

namespace EpRigidity.R1

open Finset

/-- The conclusion of `test_approx` for the prime `p` with constants `Cp1`, `Cp2`. -/
def TestSpec (c₀ p : ℕ) [Fact p.Prime] (Cp1 Cp2 : ℝ) : Prop :=
  ∀ (r h b d m : ℕ) [NeZero r] (C : ModCirc (b * h) d m), C.InG c₀ →
    ∀ (κ : ZMod (p ^ m.factorization p)) (ε : ℝ), 0 < ε → ε ≤ 1 →
      ∃ Ct : Matrix (Vec r h) (Vec r h) (ZMod p), (∀ x y, Ct x y = 0 ∨ Ct x y = 1) ∧
        IsLowRank ((C.nb + C.na + 1) ^ (p ^ m.factorization p - 1) *
          rGate p Cp1 Cp2 (b * h) C.size (C.nb + C.na) d ε ^ (p ^ m.factorization p - 1)) Ct ∧
        ((univ.filter fun q : Vec r h × Vec r h => Ct q.1 q.2 ≠
            if ((C.Lint (enc r b h q.1) (enc r b h q.2) : ℤ) : ZMod (p ^ m.factorization p)) = κ
            then 1 else 0).card : ℝ) ≤
          ((C.nb + C.na : ℕ) : ℝ) * ε * ((univ : Finset (Vec r h × Vec r h)).card : ℝ)

theorem test_spec {c₀ : ℕ} (hW61 : W_lem61 c₀) (hW51 : W_lem51) (p : ℕ) [Fact p.Prime] :
    ∃ Cp1 Cp2 : ℝ, TestSpec c₀ p Cp1 Cp2 :=
  test_approx hW61 hW51 p

/-- Low rank is preserved by ring homomorphisms applied entrywise. -/
theorem IsLowRank.map {X Y F G : Type} [Field F] [Field G] (φ : F →+* G) {R : ℕ} {M : Matrix X Y F}
    (hM : IsLowRank R M) : IsLowRank R (fun x y => φ (M x y)) := by
  obtain ⟨ι, _, u, v, hc, huv⟩ := hM
  refine ⟨ι, inferInstance, fun k x => φ (u k x), fun k y => φ (v k y), hc, fun x y => ?_⟩
  show φ (M x y) = ∑ k, φ (u k x) * φ (v k y)
  rw [huv x y, map_sum]
  exact Finset.sum_congr rfl fun k _ => map_mul φ _ _

/-! ### The constants -/

/-- `σ₀ = (2r+1)^{1-R}`. -/
noncomputable def s071 (r R : ℕ) : ℝ := ((2 * r + 1 : ℕ) : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ R

/-- `ε = σ₀/(8r)`. -/
noncomputable def eps71 (r R : ℕ) : ℝ := s071 r R / (8 * r)

/-- `δ = σ₀/(4r)`. -/
noncomputable def delta71 (r R : ℕ) : ℝ := s071 r R / (4 * r)

/-- The number of copies `T = ⌈2^{16} r/δ²⌉`. -/
noncomputable def T71 (r R : ℕ) : ℕ := ⌈(2:ℝ) ^ 16 * r / delta71 r R ^ 2⌉₊

theorem s071_pos (r R : ℕ) : 0 < s071 r R := by
  unfold s071
  positivity

theorem eps71_pos (r R : ℕ) (hr : 0 < r) : 0 < eps71 r R :=
  div_pos (s071_pos r R) (mul_pos (by norm_num) (Nat.cast_pos.mpr hr))

theorem delta71_pos (r R : ℕ) (hr : 0 < r) : 0 < delta71 r R :=
  div_pos (s071_pos r R) (mul_pos (by norm_num) (Nat.cast_pos.mpr hr))

theorem eps71_le_one (r R : ℕ) (hr : 1 ≤ r) : eps71 r R ≤ 1 := by
  have hc1 : (1:ℝ) ≤ ((2 * r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * r + 1)
  have hs : s071 r R ≤ ((2 * r + 1 : ℕ) : ℝ) := div_le_self (by positivity) (one_le_pow₀ hc1)
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  unfold eps71
  rw [div_le_one (by linarith)]
  push_cast at hs
  linarith

theorem T71_spec (r R : ℕ) (hr : 0 < r) : (2:ℝ) ^ 16 * r ≤ (T71 r R : ℝ) * delta71 r R ^ 2 := by
  have hd : 0 < delta71 r R ^ 2 := pow_pos (delta71_pos r R hr) 2
  have h1 : (2:ℝ) ^ 16 * r / delta71 r R ^ 2 ≤ T71 r R := Nat.le_ceil _
  rwa [div_le_iff₀ hd] at h1

/-! ### One circuit -/

/-- **The rank lower bound for one circuit.** -/
theorem circuit_core (c₀ : ℕ) (hW1 : W_thm1_Zr) {r : ℕ} [hr : Fact r.Prime] {m : ℕ}
    (hrm : ¬ r ∣ m) {d h : ℕ} (Cp1 Cp2 : ℕ → ℝ)
    (hCp : ∀ (p : ℕ) (hp : Fact p.Prime), @TestSpec c₀ p hp (Cp1 p) (Cp2 p))
    (C : ModCirc (bitsPer r * h) d m) (hC : C.InG c₀) (L : List (Slice m)) (hV : ValidElim C.A L)
    (hE : EmptiesCoord L) (R : ℕ) (hLR : L.length ≤ R) (hcomp : C.Computes (ValidEnc r) (fR r))
    (h16 : 16 ≤ Real.logb 2 ((r:ℝ) ^ h)) :
    ∃ p ∈ m.primeFactors, (1 / 7 : ℝ) * Real.sqrt (16 * Real.logb 2 ((r:ℝ) ^ h)) <
      Real.logb 2 (((r * (2 ^ T71 r R * (((C.nb + C.na + 1) ^ (p ^ m.factorization p - 1) *
        rGate p (Cp1 p) (Cp2 p) (bitsPer r * h) C.size (C.nb + C.na) d
          (eps71 r R / max 1 ((C.nb + C.na : ℕ) : ℝ)) ^ (p ^ m.factorization p - 1)) * r + 1) ^
            T71 r R) : ℕ) : ℝ)) := by
  have : NeZero r := ⟨hr.out.ne_zero⟩
  have hrpos : 0 < r := hr.out.pos
  have hr2 : (2:ℝ) ≤ r := by exact_mod_cast hr.out.two_le
  have hb : r ≤ 2 ^ bitsPer r := le_two_pow_bitsPer r
  have hcardV : (Fintype.card (Vec r h) : ℝ) = (r:ℝ) ^ h := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]
  have hN2 : ((univ : Finset (Vec r h × Vec r h)).card : ℝ) = ((r:ℝ) ^ h) ^ 2 := by
    rw [Finset.card_univ, Fintype.card_prod, Nat.cast_mul, hcardV, sq]
  have hNpos : (0:ℝ) < ((r:ℝ) ^ h) ^ 2 := by
    have : (0:ℝ) < (r:ℝ) ^ h := pow_pos (by linarith) h
    positivity
  -- the residue of the output gate on encodings
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Vec r h → Vec r h → ZMod m,
      ξ = fun x y => ((C.Lint (enc r (bitsPer r) h x) (enc r (bitsPer r) h y) : ℤ) : ZMod m) :=
    ⟨_, rfl⟩
  have hf : ∀ x y, ξ x y ∈ C.A ↔ ipZ x y = 0 := by
    intro x y
    have h1 := hcomp (enc r (bitsPer r) h x) (enc r (bitsPer r) h y) (validEnc_enc hb x)
      (validEnc_enc hb y)
    unfold ModCirc.out at h1
    rw [ModCirc.out_sum_eq, fR_enc hb x y] at h1
    rw [hξ]
    exact h1
  -- the single-prime test
  obtain ⟨t, ht, o, hσ, hν⟩ :=
    single_prime_test hV hE ξ (fun x y => ipZ x y = 0) hf r hr.out.one_lt.le
  have hpmem : ((L[t]'ht).1 : ℕ) ∈ m.primeFactors := (L[t]'ht).1.2
  have hpprime : ((L[t]'ht).1 : ℕ).Prime := Nat.prime_of_mem_primeFactors hpmem
  have hpF : Fact ((L[t]'ht).1 : ℕ).Prime := ⟨hpprime⟩
  have hdec : DecidableEq (AlgebraicClosure (ZMod ((L[t]'ht).1 : ℕ))) := Classical.decEq _
  have hpr : ((L[t]'ht).1 : ℕ) ≠ r := fun hpr =>
    hrm (hpr ▸ Nat.dvd_of_mem_primeFactors hpmem)
  refine ⟨((L[t]'ht).1 : ℕ), hpmem, ?_⟩
  -- the approximation `C̃` over `𝔽_p`
  have hεpos : 0 < eps71 r R := eps71_pos r R hrpos
  have hε1 : eps71 r R ≤ 1 := eps71_le_one r R hr.out.one_lt.le
  have hmax1 : (1:ℝ) ≤ max 1 ((C.nb + C.na : ℕ) : ℝ) := le_max_left _ _
  have hε'pos : 0 < eps71 r R / max 1 ((C.nb + C.na : ℕ) : ℝ) := div_pos hεpos (by linarith)
  have hε'1 : eps71 r R / max 1 ((C.nb + C.na : ℕ) : ℝ) ≤ 1 :=
    (div_le_self hεpos.le hmax1).trans hε1
  obtain ⟨Ct, hCt01, hCtR, hCterr⟩ := hCp ((L[t]'ht).1 : ℕ) hpF r h (bitsPer r) d m C hC
    (L[t]'ht).2 (eps71 r R / max 1 ((C.nb + C.na : ℕ) : ℝ)) hε'pos hε'1
  have hSε : ((C.nb + C.na : ℕ) : ℝ) * (eps71 r R / max 1 ((C.nb + C.na : ℕ) : ℝ)) ≤ eps71 r R := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith [le_max_right (1:ℝ) ((C.nb + C.na : ℕ) : ℝ)]
  have hle2 : ((C.nb + C.na : ℕ) : ℝ) * (eps71 r R / max 1 ((C.nb + C.na : ℕ) : ℝ)) *
      ((univ : Finset (Vec r h × Vec r h)).card : ℝ) ≤ eps71 r R * ((r:ℝ) ^ h) ^ 2 := by
    rw [hN2]
    exact mul_le_mul_of_nonneg_right hSε hNpos.le
  have hEp := hCterr.trans hle2
  -- the exact test and its two classes
  have hDiff : ∀ q : Vec r h × Vec r h,
      (res m ((L[t]'ht).1 : ℕ) (ξ q.1 q.2) = (L[t]'ht).2) ↔
      (((C.Lint (enc r (bitsPer r) h q.1) (enc r (bitsPer r) h q.2) : ℤ) :
        ZMod (((L[t]'ht).1 : ℕ) ^ m.factorization ((L[t]'ht).1 : ℕ))) = (L[t]'ht).2) := by
    intro q
    rw [hξ]
    show res m ((L[t]'ht).1 : ℕ)
        ((C.Lint (enc r (bitsPer r) h q.1) (enc r (bitsPer r) h q.2) : ℤ) : ZMod m) = (L[t]'ht).2 ↔
      ((C.Lint (enc r (bitsPer r) h q.1) (enc r (bitsPer r) h q.2) : ℤ) :
        ZMod (ppow m ((L[t]'ht).1 : ℕ))) = (L[t]'ht).2
    rw [map_intCast]
  rw [hcardV] at hσ
  obtain ⟨σc, hσc⟩ : ∃ x : ℝ, x = ((univ.filter fun q : Vec r h × Vec r h =>
      res m ((L[t]'ht).1 : ℕ) (ξ q.1 q.2) = (L[t]'ht).2 ∧ (ipZ q.1 q.2 = 0 ↔ o = true)).card : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨νc, hνc⟩ : ∃ x : ℝ, x = ((univ.filter fun q : Vec r h × Vec r h =>
      res m ((L[t]'ht).1 : ℕ) (ξ q.1 q.2) = (L[t]'ht).2 ∧ ¬ (ipZ q.1 q.2 = 0 ↔ o = true)).card : ℝ) :=
    ⟨_, rfl⟩
  have hσ' : ((2 * r + 1 : ℕ) : ℝ) * ((r:ℝ) ^ h) ^ 2 ≤ ((2 * r + 1 : ℕ) : ℝ) ^ L.length * σc := by
    rw [hσc]
    exact hσ
  have hν' : 2 * (r : ℝ) * νc ≤ σc := by
    rw [hσc, hνc]
    exact hν
  have hσnn : 0 ≤ σc := by
    rw [hσc]
    positivity
  have hσ0 : s071 r R * ((r:ℝ) ^ h) ^ 2 ≤ σc := by
    have hc1 : (1:ℝ) ≤ ((2 * r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * r + 1)
    have hpowle : ((2 * r + 1 : ℕ) : ℝ) ^ L.length ≤ ((2 * r + 1 : ℕ) : ℝ) ^ R :=
      pow_le_pow_right₀ hc1 hLR
    have h2 : ((2 * r + 1 : ℕ) : ℝ) * ((r:ℝ) ^ h) ^ 2 ≤ ((2 * r + 1 : ℕ) : ℝ) ^ R * σc :=
      hσ'.trans (mul_le_mul_of_nonneg_right hpowle hσnn)
    unfold s071
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  -- the approximation over an algebraic closure `K` of `𝔽_p`
  obtain ⟨Ck, hCk⟩ : ∃ Ck : Matrix (Vec r h) (Vec r h) (AlgebraicClosure (ZMod ((L[t]'ht).1 : ℕ))),
      Ck = fun x y => algebraMap (ZMod ((L[t]'ht).1 : ℕ)) _ (Ct x y) := ⟨_, rfl⟩
  have hCk01 : ∀ x y, Ck x y = 0 ∨ Ck x y = 1 := by
    intro x y
    rw [hCk]
    rcases hCt01 x y with h0 | h0
    · left
      show algebraMap (ZMod ((L[t]'ht).1 : ℕ)) _ (Ct x y) = 0
      rw [h0, map_zero]
    · right
      show algebraMap (ZMod ((L[t]'ht).1 : ℕ)) _ (Ct x y) = 1
      rw [h0, map_one]
  have hCkR := hCtR.map (algebraMap (ZMod ((L[t]'ht).1 : ℕ))
    (AlgebraicClosure (ZMod ((L[t]'ht).1 : ℕ))))
  rw [← hCk] at hCkR
  -- the wrong entries of `C̃` against the exact test
  obtain ⟨E, hEdef⟩ : ∃ x : ℝ, x = ((univ.filter fun q : Vec r h × Vec r h =>
      Ck q.1 q.2 ≠ if res m ((L[t]'ht).1 : ℕ) (ξ q.1 q.2) = (L[t]'ht).2 then 1 else 0).card : ℝ) :=
    ⟨_, rfl⟩
  have hE_le : E ≤ eps71 r R * ((r:ℝ) ^ h) ^ 2 := by
    rw [hEdef]
    refine le_trans ?_ hEp
    refine Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro q hq
    rw [Finset.mem_filter] at hq ⊢
    refine ⟨hq.1, fun heq => hq.2 ?_⟩
    rw [hCk]
    show algebraMap (ZMod ((L[t]'ht).1 : ℕ)) _ (Ct q.1 q.2) = _
    rw [heq]
    by_cases hd : res m ((L[t]'ht).1 : ℕ) (ξ q.1 q.2) = (L[t]'ht).2
    · rw [ite_eq_left ((hDiff q).mp hd), ite_eq_left hd, map_one]
    · rw [ite_eq_right (fun h' => hd ((hDiff q).mpr h')), ite_eq_right hd, map_zero]
  have hE0 : 0 ≤ E := by
    rw [hEdef]
    positivity
  have hE8 : 8 * (r:ℝ) * E ≤ s071 r R * ((r:ℝ) ^ h) ^ 2 := by
    have h8 : (8:ℝ) * r ≠ 0 := mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hrpos.ne')
    have hc : (8:ℝ) * r * (s071 r R / (8 * r)) = s071 r R := by
      rw [mul_comm]
      exact div_mul_cancel₀ _ h8
    calc 8 * (r:ℝ) * E ≤ 8 * r * (eps71 r R * ((r:ℝ) ^ h) ^ 2) :=
          mul_le_mul_of_nonneg_left hE_le (by positivity)
      _ = 8 * r * (s071 r R / (8 * r)) * ((r:ℝ) ^ h) ^ 2 := by
          unfold eps71
          ring
      _ = s071 r R * ((r:ℝ) ^ h) ^ 2 := by rw [hc]
  -- the gap of the marking rates
  have hcntA := cntA_eq Ck
  have hcntB := cntB_eq Ck
  have hB0 : 0 ≤ cntB Ck := by
    rw [hcntB]
    positivity
  have T1 := count_transfer (fun q : Vec r h × Vec r h => Ck q.1 q.2)
    (fun q => res m ((L[t]'ht).1 : ℕ) (ξ q.1 q.2) = (L[t]'ht).2) (fun q => ipZ q.1 q.2 = 0)
  have T2 := count_transfer (fun q : Vec r h × Vec r h => Ck q.1 q.2)
    (fun q => res m ((L[t]'ht).1 : ℕ) (ξ q.1 q.2) = (L[t]'ht).2) (fun q => ipZ q.1 q.2 ≠ 0)
  have hcase : (σc ≤ cntA Ck + E ∧ cntB Ck ≤ νc + E) ∨ (σc ≤ cntB Ck + E ∧ cntA Ck ≤ νc + E) := by
    cases o with
    | false =>
      simp only [Bool.false_eq_true, iff_false, not_not] at hσc hνc
      right
      refine ⟨?_, ?_⟩
      · rw [hσc, hcntB, hEdef]
        exact T2.1
      · rw [hcntA, hνc, hEdef]
        exact T1.2
    | true =>
      simp only [iff_true] at hσc hνc
      left
      refine ⟨?_, ?_⟩
      · rw [hσc, hcntA, hEdef]
        exact T1.1
      · rw [hcntB, hνc, hEdef]
        exact T2.2
  have hgap : delta71 r R ≤
      |cntA Ck / ((r:ℝ) ^ h) ^ 2 - cntB Ck / (((r:ℝ) - 1) * ((r:ℝ) ^ h) ^ 2)| :=
    gap_arith r σc νc E (cntA Ck) (cntB Ck) (((r:ℝ) ^ h) ^ 2) (s071 r R) hr2 hNpos (s071_pos r R)
      hσ0 hν' hE8 hE0 hB0 hcase
  -- a primitive `r`-th root of unity in `K`
  have hr0p : ((r : ℕ) : ZMod ((L[t]'ht).1 : ℕ)) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact hpr ((Nat.prime_dvd_prime_iff_eq hpprime hr.out).mp h0)
  have : NeZero ((r : ℕ) : ZMod ((L[t]'ht).1 : ℕ)) := ⟨hr0p⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot
    (AlgebraicClosure (ZMod ((L[t]'ht).1 : ℕ))) r
  have hrK : ((r : ℕ) : AlgebraicClosure (ZMod ((L[t]'ht).1 : ℕ))) ≠ 0 := by
    rw [← map_natCast (algebraMap (ZMod ((L[t]'ht).1 : ℕ))
      (AlgebraicClosure (ZMod ((L[t]'ht).1 : ℕ)))) r]
    exact (map_ne_zero _).mpr hr0p
  -- the amplification and Williams' Theorem 1
  obtain ⟨F, hFR, hFerr⟩ := amplify ω Ck hCk01 hCkR (delta71 r R) (delta71_pos r R hrpos) hgap
    (T71 r R) (T71_spec r R hrpos)
  have hsupp : ((univ.filter fun q : Vec r h × Vec r h =>
      ω ^ (ipZ q.1 q.2).val - F q.1 q.2 ≠ 0).card : ℝ) ≤
      (2 : ℝ) ^ (-(16 : ℝ)) * ((r:ℝ) ^ h) ^ 2 := by
    have hrp : (2 : ℝ) ^ (-(16 : ℝ)) * ((r:ℝ) ^ h) ^ 2 = ((r:ℝ) ^ h) ^ 2 / 2 ^ 16 := by
      rw [show (-(16 : ℝ)) = -((16 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
      ring
    rw [hrp]
    refine le_trans ?_ hFerr
    refine Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨hq.1, fun heq => hq.2 (by rw [heq, sub_self])⟩
  have hW := hW1 r h (AlgebraicClosure (ZMod ((L[t]'ht).1 : ℕ))) ω hr.out hrK hω h16 16 le_rfl h16
    F (fun x y => ω ^ (ipZ x y).val - F x y)
    (fun x y => by show ω ^ (ipZ x y).val = F x y + (ω ^ (ipZ x y).val - F x y); ring)
    (by convert hsupp)
  have hpos : 0 < (1 / 7 : ℝ) * Real.sqrt (16 * Real.logb 2 ((r:ℝ) ^ h)) := by
    apply mul_pos (by norm_num)
    apply Real.sqrt_pos.mpr
    linarith
  have hrank_pos : (0:ℝ) < F.rank := by
    rcases Nat.eq_zero_or_pos F.rank with h0 | h0
    · exfalso
      rw [h0, Nat.cast_zero, Real.logb_zero] at hW
      linarith
    · exact_mod_cast h0
  calc (1 / 7 : ℝ) * Real.sqrt (16 * Real.logb 2 ((r:ℝ) ^ h)) < Real.logb 2 (F.rank : ℝ) := hW
    _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) hrank_pos (by exact_mod_cast hFR.rank_le)

end EpRigidity.R1
