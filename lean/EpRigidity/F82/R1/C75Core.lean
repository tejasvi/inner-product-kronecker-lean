import EpRigidity.F82.R1.C75Rect
import EpRigidity.F82.R1.C75Hyp

/-!
# The rank lower bound for one circuit (proof of Theorem 7.5, paragraphs 2-5 and the application of Theorem 1)

`circuit_core75`: a `MOD_m^A ∘ AC⁰_d ∘ 𝒢` circuit computing `f_q` on valid encodings, whose accepting set `A`
is the complement of a product under the Chinese remainder theorem (`IsCRTProduct m Aᶜ`), with `q` not a power
of a prime dividing `m`, gives a prime `p ∣ m` and a prime `ℓ ∣ q` (inside the proof `ℓ ≠ p`; the conclusion
does not record it) such that with `n₁ = ℓ^{v_ℓ(q)}`
`(1/7) √(16 log₂ n₁^h) < log₂ (n₁ 2^{T'} ((S'+1)^{p^e-1} rGate^{p^e-1} n₁ + 1)^{T'})`, with `T' = T71 n₁ R*`
copies and `R* = R75 q m = 16 q² r_m² + 1`.  The first paragraph of the proof (complementing `A`, the
projection to `f_q`) is in `thm75`, and the log-rank bound of the last paragraph is `rank_log_le75`.

The steps are those of the proof of Theorem 7.5: the tests `T_p = [L mod p^e ∉ B_p]` with `T_p ≤ f_q` and
`Pr[f_q = 1] ≥ 1/q` (`card_ipZ_zero`), so some test `T_p` has density `≥ σ₀ = 1/(q r_m)` (union bound over the
`r_m` primes); a prime `ℓ ≠ p` dividing `q` and the coprime split `q = n₁ n₂`; the approximation `C̃` of `T_p`
over `𝔽_p` (`test_approx_set`), taken over an algebraic closure `K` of `𝔽_p`; a good rectangle
(`rect_select`, `vecCRT`); the gap of the marking rates on it (`gap_rect`); the one-sided amplification over
`ℤ_{n₁}^h` (`amplify1s`) with a primitive `n₁`-th root of unity in `K` (which exists since `p ∤ n₁`); and
Williams' Theorem 1 for `ℤ_{n₁}^h` (`W_thm1_ZN`) with `A = 16`.

The constants: `σ₀ = 1/(q r_m)` (`sig75`); the per-gate error `ε/max(1, S')` with `ε = eps71 n₁ R*`, the
gap `δ = delta71 n₁ R*` and `T' = T71 n₁ R*` copies, so that `ε ≤ σ₀²/128` (`eps71_R75`) and `δ ≤ σ₀/4`
(`delta71_R75`). (The paper takes `ε = σ₀²/(128 q')` and `T' = ⌈11 σ₀^{-2}(ln ℓ^a + 12)⌉`; the constants only
enter `c` and `k₀`.)
-/

namespace EpRigidity.R1

open Finset

/-- `R* = 16 q² r_m² + 1`, the parameter of the constants `eps71`, `delta71`, `T71` for Theorem 7.5. -/
def R75 (q m : ℕ) : ℕ := 16 * q ^ 2 * m.primeFactors.card ^ 2 + 1

/-- `σ₀ = 1/(q r_m)`. -/
noncomputable def sig75 (q m : ℕ) : ℝ := 1 / ((q : ℝ) * m.primeFactors.card)

theorem sig75_pos {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m.primeFactors.card) : 0 < sig75 q m := by
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hm1 : (1:ℝ) ≤ (m.primeFactors.card : ℝ) := by exact_mod_cast hm
  unfold sig75
  exact div_pos one_pos (mul_pos (by linarith) (by linarith))

theorem s071_R75 (r q m : ℕ) (hq : 1 ≤ q) (hm : 1 ≤ m.primeFactors.card) (hr : 1 ≤ r) :
    s071 r (R75 q m) ≤ 1 / (16 * (q:ℝ) ^ 2 * (m.primeFactors.card : ℝ) ^ 2) := by
  have hc0 : (0:ℝ) < ((2 * r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * r + 1)
  have hcne : ((2 * r + 1 : ℕ) : ℝ) ≠ 0 := hc0.ne'
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hm1 : (1:ℝ) ≤ (m.primeFactors.card : ℝ) := by exact_mod_cast hm
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 16 * q ^ 2 * m.primeFactors.card ^ 2 := ⟨_, rfl⟩
  have hKr : (K : ℝ) = 16 * (q:ℝ) ^ 2 * (m.primeFactors.card : ℝ) ^ 2 := by
    rw [hK]
    norm_cast
  have hKpos : (0:ℝ) < K := by
    rw [hKr]
    have : (0:ℝ) < (q:ℝ) ^ 2 := by positivity
    have : (0:ℝ) < (m.primeFactors.card : ℝ) ^ 2 := by positivity
    positivity
  have hR : R75 q m = K + 1 := by rw [R75, hK]
  -- Bernoulli: `K ≤ (2r+1)^K`
  have hbern : (K : ℝ) ≤ ((2 * r + 1 : ℕ) : ℝ) ^ K := by
    have h1 := one_add_mul_le_pow (a := (2 * (r:ℝ))) (by linarith) K
    have h2 : ((2 * r + 1 : ℕ) : ℝ) = 1 + 2 * (r:ℝ) := by
      push_cast
      ring
    rw [h2]
    have h3 : (K : ℝ) * 1 ≤ (K : ℝ) * (2 * (r:ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hKpos.le
    linarith
  have hs : s071 r (R75 q m) = 1 / ((2 * r + 1 : ℕ) : ℝ) ^ K := by
    unfold s071
    rw [hR, pow_succ, mul_comm (((2 * r + 1 : ℕ) : ℝ) ^ K), ← div_div, div_self hcne]
  rw [hs, ← hKr]
  exact one_div_le_one_div_of_le hKpos hbern

/-- `ε = eps71 n₁ R* ≤ σ₀²/128`. -/
theorem eps71_R75 (r q m : ℕ) (hq : 1 ≤ q) (hm : 1 ≤ m.primeFactors.card) (hr : 1 ≤ r) :
    eps71 r (R75 q m) ≤ sig75 q m ^ 2 / 128 := by
  have hs := s071_R75 r q m hq hm hr
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hspos := s071_pos r (R75 q m)
  have hsig : sig75 q m ^ 2 / 128 =
      1 / (16 * (q:ℝ) ^ 2 * (m.primeFactors.card : ℝ) ^ 2) / 8 := by
    unfold sig75
    ring
  rw [hsig]
  unfold eps71
  calc s071 r (R75 q m) / (8 * r) ≤ s071 r (R75 q m) / 8 :=
        div_le_div_of_nonneg_left hspos.le (by norm_num) (by linarith)
    _ ≤ _ := div_le_div_of_nonneg_right hs (by norm_num)

/-- `δ = delta71 n₁ R* ≤ σ₀/4`. -/
theorem delta71_R75 (r q m : ℕ) (hq : 1 ≤ q) (hm : 1 ≤ m.primeFactors.card) (hr : 1 ≤ r) :
    delta71 r (R75 q m) ≤ sig75 q m / 4 := by
  have hs := s071_R75 r q m hq hm hr
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hspos := s071_pos r (R75 q m)
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hm1 : (1:ℝ) ≤ (m.primeFactors.card : ℝ) := by exact_mod_cast hm
  have ht : (1:ℝ) ≤ (q:ℝ) * (m.primeFactors.card : ℝ) := one_le_mul_of_one_le_of_one_le hq1 hm1
  have h2 : 1 / (16 * (q:ℝ) ^ 2 * (m.primeFactors.card : ℝ) ^ 2) ≤
      1 / ((q:ℝ) * (m.primeFactors.card : ℝ)) := by
    apply one_div_le_one_div_of_le (by linarith)
    nlinarith [ht]
  unfold sig75 delta71
  calc s071 r (R75 q m) / (4 * r) ≤ s071 r (R75 q m) / 4 :=
        div_le_div_of_nonneg_left hspos.le (by norm_num) (by linarith)
    _ ≤ 1 / (16 * (q:ℝ) ^ 2 * (m.primeFactors.card : ℝ) ^ 2) / 4 :=
        div_le_div_of_nonneg_right hs (by norm_num)
    _ ≤ 1 / ((q:ℝ) * (m.primeFactors.card : ℝ)) / 4 := div_le_div_of_nonneg_right h2 (by norm_num)

open Classical in
set_option maxHeartbeats 1000000 in
/-- **The rank lower bound for one circuit** (proof of Theorem 7.5). -/
theorem circuit_core75 (c₀ : ℕ) (hW1 : W_thm1_ZN) {q m d h : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m)
    (hqm : ∀ p ∈ m.primeFactors, ∃ ℓ ∈ q.primeFactors, ℓ ≠ p)
    (Cp1 Cp2 : ℕ → ℝ) (hCp : ∀ (p : ℕ) (hp : Fact p.Prime), @TestSpecSet c₀ p hp (Cp1 p) (Cp2 p))
    (C : ModCirc (bitsPer q * h) d m) (hC : C.InG c₀) (hA : IsCRTProduct m C.Aᶜ)
    (hcomp : C.Computes (ValidEnc q) (fR q)) (hh : 16 ≤ h) :
    ∃ p ∈ m.primeFactors, ∃ ℓ ∈ q.primeFactors,
      (1 / 7 : ℝ) * Real.sqrt (16 * Real.logb 2 (((ℓ ^ q.factorization ℓ : ℕ) : ℝ) ^ h)) <
        Real.logb 2 ((((ℓ ^ q.factorization ℓ) * (2 ^ T71 (ℓ ^ q.factorization ℓ) (R75 q m) *
          (((C.nb + C.na + 1) ^ (p ^ m.factorization p - 1) *
            rGate p (Cp1 p) (Cp2 p) (bitsPer q * h) C.size (C.nb + C.na) d
              (eps71 (ℓ ^ q.factorization ℓ) (R75 q m) / max 1 ((C.nb + C.na : ℕ) : ℝ)) ^
                (p ^ m.factorization p - 1)) * (ℓ ^ q.factorization ℓ) + 1) ^
                  T71 (ℓ ^ q.factorization ℓ) (R75 q m)) : ℕ) : ℝ)) := by
  have hq0 : NeZero q := ⟨by omega⟩
  have hb : q ≤ 2 ^ bitsPer q := le_two_pow_bitsPer q
  have hrm1 : 1 ≤ m.primeFactors.card :=
    Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
  have hcpos : (0:ℝ) < (m.primeFactors.card : ℝ) := by exact_mod_cast hrm1
  have hcardV : (Fintype.card (Vec q h) : ℝ) = (q:ℝ) ^ h := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]
  have hqpos : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  -- the output gate accepts exactly when `⟨x, y⟩ ≡ 0`
  have hf : ∀ x y : Vec q h,
      ((C.Lint (enc q (bitsPer q) h x) (enc q (bitsPer q) h y) : ℤ) : ZMod m) ∈ C.A ↔ ipZ x y = 0 := by
    intro x y
    have h1 := hcomp (enc q (bitsPer q) h x) (enc q (bitsPer q) h y) (validEnc_enc hb x)
      (validEnc_enc hb y)
    unfold ModCirc.out at h1
    rw [ModCirc.out_sum_eq, fR_enc hb x y] at h1
    exact h1
  -- the complement of a product: it accepts exactly when some `T_p = 1`
  obtain ⟨B, hB⟩ := hA
  have hacc : ∀ x y : Vec q h, ipZ x y = 0 ↔ ∃ p ∈ m.primeFactors,
      ((C.Lint (enc q (bitsPer q) h x) (enc q (bitsPer q) h y) : ℤ) :
        ZMod (p ^ m.factorization p)) ∉ B p := by
    intro x y
    rw [← hf x y]
    have h1 := hB (C.Lint (enc q (bitsPer q) h x) (enc q (bitsPer q) h y))
    constructor
    · intro hin
      by_contra hall
      have hall' : ∀ p ∈ m.primeFactors, ((C.Lint (enc q (bitsPer q) h x)
          (enc q (bitsPer q) h y) : ℤ) : ZMod (p ^ m.factorization p)) ∈ B p :=
        fun p hp => Classical.byContradiction fun hnot => hall ⟨p, hp, hnot⟩
      exact (Set.mem_compl_iff _ _).mp (h1.mpr hall') hin
    · rintro ⟨p, hp, hnot⟩
      by_contra hnin
      exact hnot ((h1.mp ((Set.mem_compl_iff _ _).mpr hnin)) p hp)
  obtain ⟨Tp, hTp⟩ : ∃ Tp : ℕ → Vec q h → Vec q h → Prop, Tp = fun p x y =>
      ((C.Lint (enc q (bitsPer q) h x) (enc q (bitsPer q) h y) : ℤ) :
        ZMod (p ^ m.factorization p)) ∉ B p := ⟨_, rfl⟩
  -- `Pr[f_q = 1] ≥ 1/q`
  have hdensR : ((q:ℝ) ^ h) ^ 2 ≤
      (q:ℝ) * ((univ.filter fun z : Vec q h × Vec q h => ipZ z.1 z.2 = 0).card : ℝ) := by
    have h1 : ((Fintype.card (Vec q h) * Fintype.card (Vec q h) : ℕ) : ℝ) ≤
        ((q * (univ.filter fun z : Vec q h × Vec q h => ipZ z.1 z.2 = 0).card : ℕ) : ℝ) := by
      exact_mod_cast card_ipZ_zero
    rw [Nat.cast_mul, Nat.cast_mul, hcardV] at h1
    rw [sq]
    exact h1
  -- the union bound: some `T_p` has density at least `σ₀`
  have hunion : ((univ.filter fun z : Vec q h × Vec q h => ipZ z.1 z.2 = 0).card : ℝ) ≤
      ∑ p ∈ m.primeFactors,
        ((univ.filter fun z : Vec q h × Vec q h => Tp p z.1 z.2).card : ℝ) := by
    have hsub : (univ.filter fun z : Vec q h × Vec q h => ipZ z.1 z.2 = 0) ⊆
        m.primeFactors.biUnion fun p => univ.filter fun z : Vec q h × Vec q h => Tp p z.1 z.2 := by
      intro z hz
      rw [Finset.mem_filter] at hz
      obtain ⟨p, hp, hnot⟩ := (hacc z.1 z.2).mp hz.2
      refine Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [hTp]
      exact hnot
    have hle := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact_mod_cast hle
  obtain ⟨p, hpmem, hpT⟩ := Finset.exists_le_of_sum_le (s := m.primeFactors)
    ((Nat.nonempty_primeFactors (n := m)).mpr (by omega))
    (f := fun _ => ((univ.filter fun z : Vec q h × Vec q h => ipZ z.1 z.2 = 0).card : ℝ) /
      m.primeFactors.card)
    (g := fun p => ((univ.filter fun z : Vec q h × Vec q h => Tp p z.1 z.2).card : ℝ)) (by
      rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcpos.ne']
      exact hunion)
  have hσT : sig75 q m * ((q:ℝ) ^ h) ^ 2 ≤
      ((univ.filter fun z : Vec q h × Vec q h => Tp p z.1 z.2).card : ℝ) := by
    refine le_trans ?_ hpT
    unfold sig75
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (mul_pos hqpos hcpos) hcpos]
    have h1 := mul_le_mul_of_nonneg_right hdensR hcpos.le
    linarith
  -- a prime `ℓ ≠ p` dividing `q`, and the split `q = n₁ n₂`, `n₁ = ℓ^{v_ℓ(q)}`
  obtain ⟨ℓ, hℓ, hℓp⟩ := hqm p hpmem
  refine ⟨p, hpmem, ℓ, hℓ, ?_⟩
  have hℓpr : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓ
  have hℓq : ℓ ∣ q := Nat.dvd_of_mem_primeFactors hℓ
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpmem
  have hpF : Fact p.Prime := ⟨hpprime⟩
  have hk : 0 < q.factorization ℓ := hℓpr.factorization_pos_of_dvd (by omega) hℓq
  obtain ⟨n₁, hn₁⟩ : ∃ n₁ : ℕ, ℓ ^ q.factorization ℓ = n₁ := ⟨_, rfl⟩
  have hn₁2 : 2 ≤ n₁ := by
    rw [← hn₁]
    exact Nat.one_lt_pow hk.ne' hℓpr.one_lt
  have hpn₁ : ¬ p ∣ n₁ := by
    rw [← hn₁]
    intro hdvd
    exact hℓp ((Nat.prime_dvd_prime_iff_eq hpprime hℓpr).mp (hpprime.dvd_of_dvd_pow hdvd)).symm
  obtain ⟨n₂, hn₂⟩ : ∃ n₂ : ℕ, q / n₁ = n₂ := ⟨_, rfl⟩
  have hc : n₁.Coprime n₂ := by
    rw [← hn₂, ← hn₁]
    exact (Nat.coprime_ordCompl hℓpr (by omega)).pow_left _
  have hq_eq : q = n₁ * n₂ := by
    rw [← hn₂, ← hn₁]
    exact (Nat.ordProj_mul_ordCompl_eq_self q ℓ).symm
  rw [hn₁]
  subst hq_eq
  have hn₁0 : NeZero n₁ := ⟨by omega⟩
  have hn₂0 : NeZero n₂ := ⟨fun h0 => by rw [h0, mul_zero] at hq; omega⟩
  have hn₁pos : 0 < n₁ := by omega
  -- the approximation `C̃` over `𝔽_p`
  have hεpos : 0 < eps71 n₁ (R75 (n₁ * n₂) m) := eps71_pos _ _ hn₁pos
  have hε1 : eps71 n₁ (R75 (n₁ * n₂) m) ≤ 1 := eps71_le_one _ _ (by omega)
  have hmax1 : (1:ℝ) ≤ max 1 ((C.nb + C.na : ℕ) : ℝ) := le_max_left _ _
  have hε'pos : 0 < eps71 n₁ (R75 (n₁ * n₂) m) / max 1 ((C.nb + C.na : ℕ) : ℝ) :=
    div_pos hεpos (by linarith)
  have hε'1 : eps71 n₁ (R75 (n₁ * n₂) m) / max 1 ((C.nb + C.na : ℕ) : ℝ) ≤ 1 :=
    (div_le_self hεpos.le hmax1).trans hε1
  obtain ⟨Ct, hCt01, hCtR, hCterr⟩ := hCp p hpF (n₁ * n₂) h (bitsPer (n₁ * n₂)) d m C hC (B p)
    (eps71 n₁ (R75 (n₁ * n₂) m) / max 1 ((C.nb + C.na : ℕ) : ℝ)) hε'pos hε'1
  have hSε : ((C.nb + C.na : ℕ) : ℝ) *
      (eps71 n₁ (R75 (n₁ * n₂) m) / max 1 ((C.nb + C.na : ℕ) : ℝ)) ≤ eps71 n₁ (R75 (n₁ * n₂) m) := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith [le_max_right (1:ℝ) ((C.nb + C.na : ℕ) : ℝ)]
  have hEp : ((C.nb + C.na : ℕ) : ℝ) *
      (eps71 n₁ (R75 (n₁ * n₂) m) / max 1 ((C.nb + C.na : ℕ) : ℝ)) *
        ((univ : Finset (Vec (n₁ * n₂) h × Vec (n₁ * n₂) h)).card : ℝ) ≤
      eps71 n₁ (R75 (n₁ * n₂) m) * (Fintype.card (Vec (n₁ * n₂) h) : ℝ) ^ 2 := by
    have hU : ((univ : Finset (Vec (n₁ * n₂) h × Vec (n₁ * n₂) h)).card : ℝ) =
        (Fintype.card (Vec (n₁ * n₂) h) : ℝ) ^ 2 := by
      rw [Finset.card_univ, Fintype.card_prod, Nat.cast_mul, sq]
    rw [hU]
    exact mul_le_mul_of_nonneg_right hSε (by positivity)
  -- over an algebraic closure `K` of `𝔽_p`
  have hdec : DecidableEq (AlgebraicClosure (ZMod p)) := Classical.decEq _
  obtain ⟨Ck, hCk⟩ : ∃ Ck : Matrix (Vec (n₁ * n₂) h) (Vec (n₁ * n₂) h) (AlgebraicClosure (ZMod p)),
      Ck = fun x y => algebraMap (ZMod p) _ (Ct x y) := ⟨_, rfl⟩
  have hCk01 : ∀ x y, Ck x y = 0 ∨ Ck x y = 1 := by
    intro x y
    rw [hCk]
    rcases hCt01 x y with h0 | h0
    · left
      show algebraMap (ZMod p) _ (Ct x y) = 0
      rw [h0, map_zero]
    · right
      show algebraMap (ZMod p) _ (Ct x y) = 1
      rw [h0, map_one]
  have hCkR := hCtR.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))
  rw [← hCk] at hCkR
  -- the errors of `C̃` against `T = T_p`
  have hWle : ((univ.filter fun z : Vec (n₁ * n₂) h × Vec (n₁ * n₂) h =>
      Ck z.1 z.2 ≠ if Tp p z.1 z.2 then 1 else 0).card : ℝ) ≤
      eps71 n₁ (R75 (n₁ * n₂) m) * (Fintype.card (Vec (n₁ * n₂) h) : ℝ) ^ 2 := by
    refine le_trans ?_ (hCterr.trans hEp)
    refine Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro z hz
    rw [Finset.mem_filter] at hz ⊢
    refine ⟨hz.1, fun heq => hz.2 ?_⟩
    rw [hCk]
    show algebraMap (ZMod p) _ (Ct z.1 z.2) = _
    rw [heq]
    by_cases hd : ((C.Lint (enc (n₁ * n₂) (bitsPer (n₁ * n₂)) h z.1)
        (enc (n₁ * n₂) (bitsPer (n₁ * n₂)) h z.2) : ℤ) : ZMod (p ^ m.factorization p)) ∈ B p
    · have hnT : ¬ Tp p z.1 z.2 := by
        rw [hTp]
        exact fun h' => h' hd
      rw [ite_eq_left hd, ite_eq_right hnT, map_zero]
    · have hT' : Tp p z.1 z.2 := by
        rw [hTp]
        exact hd
      rw [ite_eq_right hd, ite_eq_left hT', map_one]
  -- a good rectangle
  have hσpos : 0 < sig75 (n₁ * n₂) m := sig75_pos (by omega) hrm1
  obtain ⟨x', y', hrT, hrW⟩ := rect_select (vecCRT hc h) (Tp p)
    (fun x y => Ck x y ≠ if Tp p x y then 1 else 0) (σ := sig75 (n₁ * n₂) m)
    (ε := eps71 n₁ (R75 (n₁ * n₂) m)) hσpos (eps71_R75 n₁ (n₁ * n₂) m (by omega) hrm1 (by omega))
    (by rw [hcardV]; exact hσT) (by convert hWle)
  have hcard1 : (Fintype.card (Vec n₁ h) : ℝ) = (n₁:ℝ) ^ h := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]
  rw [hcard1] at hrT hrW
  -- on the rectangle, `T ≤ f_{n₁}`
  have hTip : ∀ x y : Vec n₁ h, Tp p (vecCRT hc h (x, x')) (vecCRT hc h (y, y')) → ipZ x y = 0 := by
    intro x y hxy
    have h0 : ipZ (vecCRT hc h (x, x')) (vecCRT hc h (y, y')) = 0 := by
      refine (hacc _ _).mpr ⟨p, hpmem, ?_⟩
      rw [hTp] at hxy
      exact hxy
    exact ipZ_vecCRT_eq_zero hc (x, x') (y, y') h0
  have hgap := gap_rect (fun x y => Ck (vecCRT hc h (x, x')) (vecCRT hc h (y, y')))
    (fun x y => Tp p (vecCRT hc h (x, x')) (vecCRT hc h (y, y'))) hTip hσpos hrT (by convert hrW)
  have hgap' := (delta71_R75 n₁ (n₁ * n₂) m (by omega) hrm1 (by omega)).trans hgap
  -- a primitive `n₁`-th root of unity in `K`
  have hn₁p : ((n₁ : ℕ) : ZMod p) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact hpn₁ h0
  have : NeZero ((n₁ : ℕ) : ZMod p) := ⟨hn₁p⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure (ZMod p)) n₁
  have hn₁K : ((n₁ : ℕ) : AlgebraicClosure (ZMod p)) ≠ 0 := by
    rw [← map_natCast (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) n₁]
    exact (map_ne_zero _).mpr hn₁p
  -- the one-sided amplification and Williams' Theorem 1
  obtain ⟨F, hFR, hFerr⟩ := amplify1s ω
    (fun x y => Ck (vecCRT hc h (x, x')) (vecCRT hc h (y, y'))) (fun x y => hCk01 _ _)
    (hCkR.comp (fun x => vecCRT hc h (x, x')) (fun y => vecCRT hc h (y, y')))
    (delta71 n₁ (R75 (n₁ * n₂) m)) (delta71_pos _ _ hn₁pos) hgap'
    (T71 n₁ (R75 (n₁ * n₂) m)) (T71_spec _ _ hn₁pos)
  have hsupp : ((univ.filter fun z : Vec n₁ h × Vec n₁ h =>
      ω ^ (ipZ z.1 z.2).val - F z.1 z.2 ≠ 0).card : ℝ) ≤
      (2 : ℝ) ^ (-(16 : ℝ)) * ((n₁:ℝ) ^ h) ^ 2 := by
    have hrp : (2 : ℝ) ^ (-(16 : ℝ)) * ((n₁:ℝ) ^ h) ^ 2 = ((n₁:ℝ) ^ h) ^ 2 / 2 ^ 16 := by
      rw [show (-(16 : ℝ)) = -((16 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
      ring
    rw [hrp]
    refine le_trans ?_ hFerr
    refine Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro z hz
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, fun heq => hz.2 (by rw [heq, sub_self])⟩
  have h16 : 16 ≤ Real.logb 2 ((n₁:ℝ) ^ h) := by
    rw [Real.logb_pow]
    have hl : 1 ≤ Real.logb 2 (n₁ : ℝ) := by
      rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn₁2)
    have hh' : (16:ℝ) ≤ h := by exact_mod_cast hh
    calc (16:ℝ) = 16 * 1 := by ring
      _ ≤ h * Real.logb 2 (n₁ : ℝ) := mul_le_mul hh' hl (by norm_num) (by linarith)
  have hW := hW1 n₁ h (AlgebraicClosure (ZMod p)) ω hn₁2 hn₁K hω h16 16 le_rfl h16
    F (fun x y => ω ^ (ipZ x y).val - F x y)
    (fun x y => by show ω ^ (ipZ x y).val = F x y + (ω ^ (ipZ x y).val - F x y); ring)
    (by convert hsupp)
  have hpos : 0 < (1 / 7 : ℝ) * Real.sqrt (16 * Real.logb 2 ((n₁:ℝ) ^ h)) := by
    apply mul_pos (by norm_num)
    apply Real.sqrt_pos.mpr
    linarith
  have hrank_pos : (0:ℝ) < F.rank := by
    rcases Nat.eq_zero_or_pos F.rank with h0 | h0
    · exfalso
      rw [h0, Nat.cast_zero, Real.logb_zero] at hW
      linarith
    · exact_mod_cast h0
  calc (1 / 7 : ℝ) * Real.sqrt (16 * Real.logb 2 ((n₁:ℝ) ^ h)) < Real.logb 2 (F.rank : ℝ) := hW
    _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) hrank_pos (by exact_mod_cast hFR.rank_le)

end EpRigidity.R1
