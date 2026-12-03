import EpRigidity.Proofs.V4.MwCover
import EpRigidity.Statements.S3Mo

/-!
# One-party lower bounds: the covers, the top gate and the density step

The proofs of Theorem 3.40 and Remark 3.43 use the bottom gates only through the block structure of
their products. A family of gates `g j x y` (with a parameter `y`) is `GateYoungP g D c κ` if every
product of at most `D` of them depends on `x` only through the count vector of `x` on a labeling
with at most `c` blocks that does not depend on `y`, and `κ`-periodically in that count vector.
For `κ = 0` the periodicity is vacuous.

* `poly_youngP`, `pp_coverP`, `digit_coverP`: the covers of Corollary 3.11 and Proposition 3.27 are
  Young sums of `κ`-periodic pieces.
* `covers`: for `D ≥ D(m)` (prime-power covers) or `D ≥ D'(m)` (digit covers), at most `m²` Young
  sums over `𝔽_p`, `p ∣ m` prime, each over at most `(s+1)^D` pieces, which all vanish where
  `m ∣ ∑ a_j g_j` and do not all vanish elsewhere.
* `gateYoung_lin`: gates `[⟨w_j, x⟩ + e_j(y) mod m' ∈ B_j]` satisfy `GateYoungP g D (m'^D) m'`
  (the common refinement of the residue classes of the weights modulo `m'`).
* `top_cases1`: a circuit computing `MOD_q^R` with `∅ ≠ R ≠ ℤ_q` has a top sum that is divisible
  by `m` on one residue class `r₀` of `|x|` modulo `q` and not divisible on another one `r₁`.
* `card_level_ge`: at least `2ⁿ/2^{q−1}` subsets of `[n]` have size `≡ r (mod q)` (an elementary
  substitute for the Fourier bound `1/q − cos(π/q)ⁿ`).
* `rare_bound`, `exp_contra`: the arithmetic of the final contradiction.
-/

open Finset MvPolynomial

namespace EpRigidity

namespace MoCover

open ThmM MwCover

variable {k s : ℕ}

/-- Products of at most `D` gates are `κ`-periodic pieces with at most `c` blocks, on labelings
that do not depend on the parameter `y`. -/
def GateYoungP (g : Fin s → BVec k → BVec k → Prop) (D c κ : ℕ) : Prop :=
  ∀ S : Finset (Fin s), S.card ≤ D → ∃ (lab : Fin k → Fin c) (Φ : (Fin c → ℕ) → BVec k → Prop),
    (∀ (t t' : Fin c → ℕ) (y : BVec k), (∀ b, t b % κ = t' b % κ) → (Φ t y ↔ Φ t' y)) ∧
    ∀ x y : BVec k, (∀ j ∈ S, g j x y) ↔ Φ (ct lab (supp x)) y

open Classical in
/-- A multilinear polynomial of degree `≤ D` in the gate values is a Young sum of `κ`-periodic
pieces. -/
theorem poly_youngP {p : ℕ} [Fact p.Prime] (g : Fin s → BVec k → BVec k → Prop) {D c κ : ℕ}
    (hc : 1 ≤ c) (hY : GateYoungP g D c κ) (P : MvPolynomial (Fin s) (ZMod p))
    (hml : ∀ μ ∈ P.support, ∀ j, μ j ≤ 1) (hdeg : P.totalDegree ≤ D) :
    ∃ (lab : (Fin s →₀ ℕ) → Fin k → Fin c) (φ : BVec k → (Fin s →₀ ℕ) → (Fin c → ℕ) → ZMod p),
      (∀ y μ, PeriodicPiece κ (φ y μ)) ∧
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
      (∀ (t t' : Fin c → ℕ) (y : BVec k), (∀ b, t b % κ = t' b % κ) → (Φ t y ↔ Φ t' y)) ∧
      (μ ∈ P.support → ∀ x y : BVec k, (∀ j ∈ μ.support, g j x y) ↔ Φ (ct lab (supp x)) y) := by
    intro μ
    by_cases hμ : μ ∈ P.support
    · obtain ⟨lab, Φ, hper, h⟩ := hY μ.support (hsupp μ hμ)
      exact ⟨lab, Φ, hper, fun _ => h⟩
    · exact ⟨fun _ => ⟨0, by omega⟩, fun _ _ => True, fun _ _ _ _ => Iff.rfl,
        fun h => absurd h hμ⟩
  choose lab Φ hper hΦ using hY'
  refine ⟨lab, fun y μ cv => P.coeff μ * (if Φ μ cv y then 1 else 0), ?_, fun x y => ?_⟩
  · intro y μ t t' htt
    show P.coeff μ * (if Φ μ t y then 1 else 0) = P.coeff μ * (if Φ μ t' y then 1 else 0)
    rw [if_congr (hper μ t t' y htt) rfl rfl]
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
  · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mp h'))]

open Classical in
/-- **Corollary 3.11** with periodic pieces: `[p^e ∤ ∑ a_j g_j]` is a Young sum of `κ`-periodic
pieces. -/
theorem pp_coverP {m p : ℕ} (hp : p ∈ m.primeFactors) (a : Fin s → ℤ)
    (g : Fin s → BVec k → BVec k → Prop) {D c κ : ℕ} (hc : 1 ≤ c) (hY : GateYoungP g D c κ)
    (hD : p ^ m.factorization p - 1 ≤ D) :
    ∃ (𝒥 : Finset (Fin s →₀ ℕ)) (lab : (Fin s →₀ ℕ) → Fin k → Fin c)
      (φ : BVec k → (Fin s →₀ ℕ) → (Fin c → ℕ) → ZMod p),
      𝒥.card ≤ (s + 1) ^ D ∧ (∀ y μ, PeriodicPiece κ (φ y μ)) ∧
      ∀ x y : BVec k, youngSum 𝒥 lab (φ y) (supp x) =
        if ((p ^ m.factorization p : ℕ) : ℤ) ∣ ∑ j, a j * (if g j x y then (1 : ℤ) else 0)
        then 0 else 1 := by
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  obtain ⟨P, hPd, hml, hcard, hev⟩ := pp_poly (p := p) (m.factorization p) a
  obtain ⟨lab, φ, hper, hφ⟩ := poly_youngP g hc hY P hml (hPd.trans hD)
  refine ⟨P.support, lab, φ, hcard.trans (Nat.pow_le_pow_right (by omega) hD), hper,
    fun x y => ?_⟩
  rw [hφ, hev, sum_zvec]

open Classical in
/-- **Proposition 3.27**, the covers, with periodic pieces: the `t`-th digit of `∑ ā_j g_j` mod
`p` is a Young sum of `κ`-periodic pieces. -/
theorem digit_coverP {p : ℕ} [Fact p.Prime] (abar : Fin s → ℕ) (t : ℕ)
    (g : Fin s → BVec k → BVec k → Prop) {D c κ : ℕ} (hc : 1 ≤ c) (hY : GateYoungP g D c κ)
    (ht : p ^ t ≤ D) :
    ∃ (𝒥 : Finset (Fin s →₀ ℕ)) (lab : (Fin s →₀ ℕ) → Fin k → Fin c)
      (φ : BVec k → (Fin s →₀ ℕ) → (Fin c → ℕ) → ZMod p),
      𝒥.card ≤ (s + 1) ^ D ∧ (∀ y μ, PeriodicPiece κ (φ y μ)) ∧
      ∀ x y : BVec k, youngSum 𝒥 lab (φ y) (supp x) =
        (((∑ j, abar j * (zvec g x y j : ℕ)) / p ^ t : ℕ) : ZMod p) := by
  obtain ⟨P, hPd, hml, hcard, hev⟩ := digit_poly (p := p) abar t
  obtain ⟨lab, φ, hper, hφ⟩ := poly_youngP g hc hY P hml (hPd.trans ht)
  refine ⟨P.support, lab, φ, hcard.trans (Nat.pow_le_pow_right (by omega) ht), hper,
    fun x y => ?_⟩
  rw [hφ, hev]

open Classical in
/-- **The covers** (Corollary 3.11 for `D ≥ D(m)`, Proposition 3.27 for `D ≥ D'(m)`): at most `m²`
Young sums, over `𝔽_p` for primes `p ∣ m`, each over at most `(s+1)^D` `κ`-periodic pieces with at
most `c` blocks; all of them vanish where `m ∣ ∑ a_j g_j`, and some of them does not vanish
elsewhere. -/
theorem covers {m c D κ : ℕ} (hm : 2 ≤ m) (hc : 1 ≤ c) (useD' : Bool)
    (hD : (if useD' then Dpm m else Dm m) ≤ D)
    (g : Fin s → BVec k → BVec k → Prop) (hY : GateYoungP g D c κ) (a : Fin s → ℤ) :
    ∃ (Rr : Finset (Σ _ : ℕ, ℕ)) (𝒥 : (Σ _ : ℕ, ℕ) → Finset (Fin s →₀ ℕ))
      (lab : (Σ _ : ℕ, ℕ) → (Fin s →₀ ℕ) → Fin k → Fin c)
      (φ : ∀ r : (Σ _ : ℕ, ℕ), BVec k → (Fin s →₀ ℕ) → (Fin c → ℕ) → ZMod r.1),
      Rr.card ≤ m ^ 2 ∧ (∀ r ∈ Rr, r.1 ∈ m.primeFactors) ∧
      (∀ r ∈ Rr, (𝒥 r).card ≤ (s + 1) ^ D) ∧ (∀ r ∈ Rr, ∀ y μ, PeriodicPiece κ (φ r y μ)) ∧
      (∀ x y, ¬ (m : ℤ) ∣ ∑ j, a j * (if g j x y then (1 : ℤ) else 0) →
        ∃ r ∈ Rr, youngSum (𝒥 r) (lab r) (φ r y) (supp x) ≠ 0) ∧
      (∀ x y, (m : ℤ) ∣ ∑ j, a j * (if g j x y then (1 : ℤ) else 0) →
        ∀ r ∈ Rr, youngSum (𝒥 r) (lab r) (φ r y) (supp x) = 0) := by
  have hpf' := card_primeFactors_le_m m
  set L : BVec k → BVec k → ℤ := fun x y => ∑ j, a j * (if g j x y then (1 : ℤ) else 0)
    with hLdef
  cases useD' with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hD
    have hcov : ∀ r : (Σ _ : ℕ, ℕ), ∃ (𝒥 : Finset (Fin s →₀ ℕ))
        (lab : (Fin s →₀ ℕ) → Fin k → Fin c)
        (φ : BVec k → (Fin s →₀ ℕ) → (Fin c → ℕ) → ZMod r.1), r.1 ∈ m.primeFactors →
        𝒥.card ≤ (s + 1) ^ D ∧ (∀ y μ, PeriodicPiece κ (φ y μ)) ∧
        ∀ x y : BVec k, youngSum 𝒥 lab (φ y) (supp x) =
          if ((r.1 ^ m.factorization r.1 : ℕ) : ℤ) ∣ L x y then 0 else 1 := by
      intro r
      by_cases hp : r.1 ∈ m.primeFactors
      · obtain ⟨𝒥, lab, φ, h1, h2, h3⟩ :=
          pp_coverP hp a g hc hY ((primePow_le_Dm m r.1 hp).trans hD)
        exact ⟨𝒥, lab, φ, fun _ => ⟨h1, h2, h3⟩⟩
      · exact ⟨∅, fun _ _ => ⟨0, by omega⟩, fun _ _ _ => 0, fun h => absurd h hp⟩
    choose 𝒥 lab φ hJ using hcov
    have hmem : ∀ r ∈ m.primeFactors.image (fun p => (⟨p, 0⟩ : Σ _ : ℕ, ℕ)),
        r.1 ∈ m.primeFactors := by
      intro r hr
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hr
      exact hp
    refine ⟨m.primeFactors.image fun p => ⟨p, 0⟩, 𝒥, lab, φ, ?_, hmem,
      fun r hr => (hJ r (hmem r hr)).1, fun r hr => (hJ r (hmem r hr)).2.1, ?_, ?_⟩
    · exact card_image_le.trans
        (hpf'.trans ((Nat.sub_le m 1).trans (Nat.le_self_pow (by norm_num) m)))
    · intro x y hxy
      rw [int_dvd_iff_primePow m (by omega)] at hxy
      push Not at hxy
      obtain ⟨p, hp, hnd⟩ := hxy
      have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      refine ⟨⟨p, 0⟩, mem_image_of_mem _ hp, ?_⟩
      rw [(hJ ⟨p, 0⟩ hp).2.2 x y, ite_eq_right hnd]
      exact one_ne_zero
    · intro x y hxy r hr
      have hp := hmem r hr
      rw [(hJ r hp).2.2 x y, ite_eq_left]
      exact (Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd m r.1)).trans hxy
  | true =>
    simp only [ite_true] at hD
    set R : Finset (Σ _ : ℕ, ℕ) := m.primeFactors.sigma fun p => range (m.factorization p)
      with hR
    set abar : ℕ → Fin s → ℕ := fun p j => (a j % ((p ^ m.factorization p : ℕ) : ℤ)).toNat
      with habar
    have hcov : ∀ rr : (Σ _ : ℕ, ℕ), ∃ (𝒥 : Finset (Fin s →₀ ℕ))
        (lab : (Fin s →₀ ℕ) → Fin k → Fin c)
        (φ : BVec k → (Fin s →₀ ℕ) → (Fin c → ℕ) → ZMod rr.1), rr ∈ R →
        𝒥.card ≤ (s + 1) ^ D ∧ (∀ y μ, PeriodicPiece κ (φ y μ)) ∧
        ∀ x y : BVec k, youngSum 𝒥 lab (φ y) (supp x) =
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
        obtain ⟨𝒥, lab, φ, h1, h2, h3⟩ := digit_coverP (p := rr.1) (abar rr.1) rr.2 g hc hY hpt
        exact ⟨𝒥, lab, φ, fun _ => ⟨h1, h2, h3⟩⟩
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
    have hL : ∀ x y, ∀ p ∈ m.primeFactors,
        (((p ^ m.factorization p : ℕ) : ℤ) ∣ L x y ↔
          p ^ m.factorization p ∣ ∑ j, abar p j * (zvec g x y j : ℕ)) := by
      intro x y p hp
      have := dvd_iff_abar p (m.factorization p) (Nat.prime_of_mem_primeFactors hp).pos a
        (fun j => (zvec g x y j : ℕ))
      rw [← this, hLdef]
      simp only
      rw [← sum_zvec g a x y]
    refine ⟨R, 𝒥, lab, φ, hRcard, fun rr hrr => (Finset.mem_sigma.mp hrr).1,
      fun rr hrr => (hJ rr hrr).1, fun rr hrr => (hJ rr hrr).2.1, ?_, ?_⟩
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
      rw [(hJ ⟨p, t⟩ hmem).2.2 x y]
      intro h0
      exact hnt ((ZMod.natCast_eq_zero_iff _ _).mp h0)
    · intro x y hxy rr hrr
      obtain ⟨hp, ht⟩ := Finset.mem_sigma.mp hrr
      have : Fact rr.1.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      rw [(hJ rr hrr).2.2 x y]
      have hdvd : ((rr.1 ^ m.factorization rr.1 : ℕ) : ℤ) ∣ L x y :=
        (Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd m rr.1)).trans hxy
      rw [hL x y rr.1 hp, pow_dvd_iff_digits] at hdvd
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (hdvd rr.2 (mem_range.mp ht))

/-! ## Gates with linear forms modulo `m'` -/

/-- `∑ᵢ f i · xᵢ = ∑_{i ∈ supp x} f i` for a `0/1` vector `x`. -/
theorem sum_mul_bit {R : Type*} [CommSemiring R] (f : Fin k → R) (x : BVec k) :
    ∑ i, f i * ((x i : ℕ) : R) = ∑ i ∈ supp x, f i := by
  classical
  rw [supp, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize x i = a
  fin_cases a <;> simp

/-- A sum over `u` of a function of the label is a sum over the blocks, weighted by the counts. -/
theorem sum_blocks {R : Type*} [CommSemiring R] {c : ℕ} (lab : Fin k → Fin c) (f : Fin c → R)
    (u : Finset (Fin k)) : ∑ i ∈ u, f (lab i) = ∑ b, f b * ((ct lab u b : ℕ) : R) := by
  classical
  rw [← Finset.sum_fiberwise u lab (fun i => f (lab i))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2]), Finset.sum_const,
    nsmul_eq_mul, mul_comm]
  rfl

/-- The counts of `u` on the blocks add up to `|u|`. -/
theorem sum_ct {c : ℕ} (lab : Fin k → Fin c) (u : Finset (Fin k)) :
    ∑ b, ct lab u b = u.card := by
  have h := sum_blocks (R := ℕ) lab (fun _ => 1) u
  simp only [Finset.sum_const, smul_eq_mul, mul_one, one_mul, Nat.cast_id] at h
  exact h.symm

/-- **Gates with linear forms modulo `m'`** (the covering step of Theorem 3.40): if
`g_j(x, y) = [⟨w_j, x⟩ + e_j(y) mod m' ∈ B_j]`, then a product of at most `D` gates depends on `x`
only through the counts of `x` modulo `m'` on the common refinement of the residue classes of the
weights modulo `m'`, which has at most `m'^D` blocks and does not depend on `y`. -/
theorem gateYoung_lin {m' D : ℕ} [NeZero m'] (g : Fin s → BVec k → BVec k → Prop)
    (w : Fin s → Fin k → ℤ) (e : Fin s → BVec k → ZMod m') (B : Fin s → Set (ZMod m'))
    (hg : ∀ j x y, g j x y ↔ (∑ i, (w j i : ZMod m') * ((x i : ℕ) : ZMod m')) + e j y ∈ B j) :
    GateYoungP g D (m' ^ D) m' := by
  classical
  intro S hS
  have hcard : Fintype.card (S → ZMod m') ≤ Fintype.card (Fin (m' ^ D)) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_coe, Fintype.card_fin]
    exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne m')) hS
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  let wv : Fin k → (S → ZMod m') := fun i j => (w j i : ZMod m')
  let lab : Fin k → Fin (m' ^ D) := fun i => emb (wv i)
  let val : S → Fin (m' ^ D) → ZMod m' := fun j b =>
    if h : ∃ v, emb v = b then h.choose j else 0
  have hval : ∀ j : S, ∀ i, val j (lab i) = (w j i : ZMod m') := by
    intro j i
    have h : ∃ v, emb v = lab i := ⟨wv i, rfl⟩
    simp only [val, dite_eq_left h]
    have hv : h.choose = wv i := emb.injective h.choose_spec
    rw [hv]
  have hlin : ∀ j : S, ∀ x : BVec k, ∑ i, (w j i : ZMod m') * ((x i : ℕ) : ZMod m') =
      ∑ b, val j b * ((ct lab (supp x) b : ℕ) : ZMod m') := by
    intro j x
    rw [sum_mul_bit, ← sum_blocks lab (val j) (supp x)]
    exact Finset.sum_congr rfl fun i _ => (hval j i).symm
  refine ⟨lab, fun cv y => ∀ j : S, (∑ b, val j b * ((cv b : ℕ) : ZMod m')) + e j y ∈ B j,
    ?_, ?_⟩
  · intro t t' y htt
    have h : ∀ b, ((t b : ℕ) : ZMod m') = ((t' b : ℕ) : ZMod m') := fun b =>
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (htt b)
    simp only [h]
  · intro x y
    constructor
    · intro h j
      have := (hg j x y).mp (h j j.2)
      rwa [hlin] at this
    · intro h j hj
      rw [hg, hlin ⟨j, hj⟩]
      exact h ⟨j, hj⟩

/-- A one-party `MOD_{m'}` gate, with the linear form computed in `ℤ_{m'}`. -/
theorem modGate1_iff {m' n : ℕ} (w : Fin n → ℤ) (B : Set (ZMod m')) (x : BVec n) :
    modGate1 m' w B x ↔ (∑ i, (w i : ZMod m') * ((x i : ℕ) : ZMod m')) ∈ B := by
  simp only [modGate1, Int.cast_sum, Int.cast_mul, Int.cast_natCast]

/-! ## The top gate -/

open Classical in
/-- **The top gate** (proof of Theorem 3.40): if `[∑ a_j G_j(x) mod m ∈ A]`, with `A = {0}` or
`A = ℤ_m ∖ {0}`, computes `MOD_q^R` with `∅ ≠ R ≠ ℤ_q`, then `m` divides the top sum on one residue
class `r₀` of `|x|` modulo `q` and divides it nowhere on another one `r₁`. -/
theorem top_cases1 {q m n s : ℕ} (hq : 2 ≤ q) (G : Fin s → BVec n → Prop) (a : Fin s → ℤ)
    (A : Set (ZMod m)) (hA : A = {0} ∨ A = {0}ᶜ) (R : Set (ZMod q)) (hR0 : R.Nonempty)
    (hR1 : R ≠ Set.univ) (hcomp : ∀ x, modTop m A a (fun j => G j x) ↔ modqR q R x) :
    ∃ r₀ r₁ : ℕ, (∀ x, (supp x).card % q = r₀ % q →
        (m : ℤ) ∣ ∑ j, a j * (if G j x then (1 : ℤ) else 0)) ∧
      (∀ x, (supp x).card % q = r₁ % q →
        ¬ (m : ℤ) ∣ ∑ j, a j * (if G j x then (1 : ℤ) else 0)) := by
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
  have hcast : ∀ L : ℤ, ((L : ℤ) : ZMod m) = 0 ↔ (m : ℤ) ∣ L := fun L =>
    ZMod.intCast_zmod_eq_zero_iff_dvd _ _
  have hlev : ∀ (x : BVec n) (ρ : ZMod q), (supp x).card % q = ρ.val % q →
      (modqR q R x ↔ ρ ∈ R) := by
    intro x ρ h
    unfold modqR
    rw [show (((supp x).card : ℕ) : ZMod q) = ρ by
      rw [← ZMod.natCast_zmod_val ρ]
      exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h]
  rcases hA with hA0 | hA0
  · refine ⟨ρ₀.val, ρ₁.val, fun x hx => ?_, fun x hx hd => ?_⟩
    · have h := (hcomp x).mpr ((hlev x ρ₀ hx).mpr hρ₀)
      rwa [hmod, hA0, Set.mem_singleton_iff, hcast] at h
    · have h : modTop m A a (fun j => G j x) := by
        rw [hmod, hA0, Set.mem_singleton_iff, hcast]
        exact hd
      exact hρ₁ ((hlev x ρ₁ hx).mp ((hcomp x).mp h))
  · refine ⟨ρ₁.val, ρ₀.val, fun x hx => ?_, fun x hx hd => ?_⟩
    · by_contra hd
      have h : modTop m A a (fun j => G j x) := by
        rw [hmod, hA0, Set.mem_compl_iff, Set.mem_singleton_iff, hcast]
        exact hd
      exact hρ₁ ((hlev x ρ₁ hx).mp ((hcomp x).mp h))
    · have h := (hcomp x).mpr ((hlev x ρ₀ hx).mpr hρ₀)
      rw [hmod, hA0, Set.mem_compl_iff, Set.mem_singleton_iff, hcast] at h
      exact h hd

/-! ## The density of a residue class -/

/-- **Density of a residue class**: for `n ≥ q − 1`, at least `2ⁿ/2^{q−1}` subsets of `[n]` have
size `≡ r (mod q)`. (Fix a `(q−1)`-set `I`; add to each subset of its complement a part of `I` of
the right size.) -/
theorem card_level_ge (n q r : ℕ) (hq : 1 ≤ q) (hn : q - 1 ≤ n) :
    2 ^ n ≤ (univ.filter fun X : Finset (Fin n) => X.card % q = r % q).card * 2 ^ (q - 1) := by
  classical
  have : NeZero q := ⟨by omega⟩
  obtain ⟨I, -, hI⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := q - 1)
    (by rw [Finset.card_univ, Fintype.card_fin]; exact hn)
  have hS : ∀ j : ℕ, ∃ S ⊆ I, S.card = ((r : ZMod q) - (j : ZMod q)).val := fun j =>
    Finset.exists_subset_card_eq (by
      rw [hI]
      have := ZMod.val_lt ((r : ZMod q) - (j : ZMod q))
      omega)
  choose S hSI hScard using hS
  let f : Finset (Fin n) → Finset (Fin n) := fun A => A ∪ S A.card
  have hmaps : Set.MapsTo f (Iᶜ.powerset : Finset (Finset (Fin n)))
      (univ.filter fun X : Finset (Fin n) => X.card % q = r % q) := by
    intro A hA
    have hA' : A ⊆ Iᶜ := Finset.mem_powerset.mp hA
    have hdisj : Disjoint A (S A.card) :=
      Finset.disjoint_of_subset_left hA'
        (Finset.disjoint_of_subset_right (hSI _) disjoint_compl_left)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, f]
    rw [Finset.card_union_of_disjoint hdisj, hScard, ← ZMod.natCast_eq_natCast_iff',
      Nat.cast_add, ZMod.natCast_zmod_val]
    ring
  have hinj : Set.InjOn f (Iᶜ.powerset : Finset (Finset (Fin n))) := by
    have e : ∀ B : Finset (Fin n), B ⊆ Iᶜ → B = f B ∩ Iᶜ := fun B hB => by
      ext i
      simp only [f, Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
      constructor
      · intro hi
        exact ⟨Or.inl hi, Finset.mem_compl.mp (hB hi)⟩
      · rintro ⟨hi | hi, hni⟩
        · exact hi
        · exact absurd (hSI _ hi) hni
    intro A hA A' hA' h
    rw [e A (Finset.mem_powerset.mp hA), e A' (Finset.mem_powerset.mp hA'), h]
  have hle := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Finset.card_powerset, Finset.card_compl, Fintype.card_fin, hI] at hle
  calc 2 ^ n = 2 ^ (n - (q - 1)) * 2 ^ (q - 1) := by rw [← pow_add, Nat.sub_add_cancel hn]
    _ ≤ _ := Nat.mul_le_mul_right _ hle

/-- Counting `0/1` vectors by their supports. -/
theorem card_supp_filter {n : ℕ} (P : Finset (Fin n) → Prop) [DecidablePred P] :
    (univ.filter fun x : BVec n => P (supp x)).card = (univ.filter P).card :=
  Finset.card_equiv (suppEquiv n) fun x => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl

/-- `card_level_ge` for `0/1` vectors. -/
theorem card_bvec_level_ge (n q r : ℕ) (hq : 1 ≤ q) (hn : q - 1 ≤ n) :
    2 ^ n ≤ (univ.filter fun x : BVec n => (supp x).card % q = r % q).card * 2 ^ (q - 1) := by
  classical
  rw [card_supp_filter (fun X : Finset (Fin n) => X.card % q = r % q)]
  exact card_level_ge n q r hq hn

/-! ## The final arithmetic -/

theorem D_ge_one (useD' : Bool) (m : ℕ) (hm : 2 ≤ m) :
    1 ≤ (if useD' then Dpm m else Dm m) := by
  cases useD'
  · exact Dm_pos m hm
  · show 1 ≤ Dpm m
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩
    exact le_trans (Nat.one_le_pow _ _ hp.pos)
      (Finset.le_sup (f := fun p => p ^ (m.factorization p - 1)) hmem)

/-- With `|𝒥| ≤ e^{εn}` and `2ε ≤ 1/(10⁴c²)`: `(c|𝒥|)² e^{−n/(5000c²)} ≤ c² e^{−n/(10⁴c²)}`. -/
theorem rare_bound {c n : ℕ} (hc : 1 ≤ c) (ε J : ℝ) (hε : 2 * ε ≤ 1 / (10 ^ 4 * (c : ℝ) ^ 2))
    (hJ0 : 0 ≤ J) (hJ : J ≤ Real.exp (ε * n)) :
    ((c : ℝ) * J) ^ 2 * Real.exp (-(n / (5000 * (c : ℝ) ^ 2))) ≤
      (c : ℝ) ^ 2 * Real.exp (-(n / (10 ^ 4 * (c : ℝ) ^ 2))) := by
  have hcpos : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have h4 : ((c : ℝ) * J) ^ 2 ≤ (c : ℝ) ^ 2 * Real.exp (2 * ε * n) := by
    rw [mul_pow, show 2 * ε * n = ε * n + ε * n by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have h5 : Real.exp (2 * ε * n) * Real.exp (-(n / (5000 * (c : ℝ) ^ 2))) ≤
      Real.exp (-(n / (10 ^ 4 * (c : ℝ) ^ 2))) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have : 2 * ε * n ≤ n / (10 ^ 4 * (c : ℝ) ^ 2) := by
      rw [div_eq_mul_one_div]
      nlinarith
    have e2 : (n : ℝ) / (5000 * (c : ℝ) ^ 2) = 2 * (n / (10 ^ 4 * (c : ℝ) ^ 2)) := by
      field_simp
      ring
    linarith
  calc ((c : ℝ) * J) ^ 2 * Real.exp (-(n / (5000 * (c : ℝ) ^ 2)))
      ≤ (c : ℝ) ^ 2 * Real.exp (2 * ε * n) * Real.exp (-(n / (5000 * (c : ℝ) ^ 2))) := by
        gcongr
    _ = (c : ℝ) ^ 2 * (Real.exp (2 * ε * n) * Real.exp (-(n / (5000 * (c : ℝ) ^ 2)))) := by ring
    _ ≤ _ := by gcongr

/-- `1 ≤ K e^{−n/(10⁴c²)}` fails once `10⁴c² ln K < n`. -/
theorem exp_contra {c n : ℕ} (hc : 1 ≤ c) (K : ℝ)
    (hK : 1 ≤ K * Real.exp (-(n / (10 ^ 4 * (c : ℝ) ^ 2))))
    (hn : 10 ^ 4 * (c : ℝ) ^ 2 * Real.log K < n) : False := by
  have hcpos : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hE0 := Real.exp_pos (-(n / (10 ^ 4 * (c : ℝ) ^ 2)))
  have hKpos : 0 < K := by
    rcases lt_or_ge 0 K with h | h
    · exact h
    · nlinarith
  have hpos : (0 : ℝ) < 10 ^ 4 * (c : ℝ) ^ 2 := by positivity
  have hlog : Real.log K < n / (10 ^ 4 * (c : ℝ) ^ 2) := by
    rw [lt_div_iff₀ hpos]
    linarith
  have : K * Real.exp (-(n / (10 ^ 4 * (c : ℝ) ^ 2))) < 1 := by
    rw [← Real.exp_log hKpos, ← Real.exp_add]
    calc Real.exp (Real.log K + -(n / (10 ^ 4 * (c : ℝ) ^ 2))) < Real.exp 0 :=
          Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  linarith

theorem lt_of_ceil_add_one_le {a : ℝ} {n : ℕ} (h : ⌈a⌉₊ + 1 ≤ n) : a < n := by
  have h1 := Nat.le_ceil a
  have h2 : ((⌈a⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast h
  push_cast at h2
  linarith

/-- The size bound: `s + 1 < e^{εn/D}` gives `(s+1)^D ≤ e^{εn}`. -/
theorem pow_le_exp_of_lt {s D n : ℕ} (hD : 1 ≤ D) (ε : ℝ)
    (hlt : (s : ℝ) + 1 < Real.exp (ε * n / D)) : ((s + 1) ^ D : ℕ) ≤ Real.exp (ε * n) := by
  calc (((s + 1) ^ D : ℕ) : ℝ) = ((s : ℝ) + 1) ^ D := by push_cast; ring
    _ ≤ (Real.exp (ε * n / D)) ^ D := pow_le_pow_left₀ (by positivity) hlt.le D
    _ = Real.exp (ε * n) := by
        rw [← Real.exp_nat_mul]
        congr 1
        have : (D : ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
        field_simp

end MoCover

end EpRigidity
