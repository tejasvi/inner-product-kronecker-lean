import EpRigidity.MDisj.Gates
import EpRigidity.MAcc.ProdCover
import EpRigidity.Proofs.M.Reduction

/-!
# Proof of Theorem 6.14 (arXiv:2612.00720v7) from the cited bound

`thr_thm_modm_disj_holds` proves `thr_thm_modm_disj`, that is, Theorem 6.14 from the named
hypothesis `WilliamsDisjSpr`, following the proof in the paper.

* `out_iff`, `normal_form`: with no `AND`/`OR` layers the output is `[L mod m ∈ A]` for the integer
  `L = ∑_j a_j [g_j]`. In case (a) and in case (b), `¬DISJ(x, y)` holds exactly when
  `L(x, y) mod p^{v_p(m)} ∈ B_p` for every prime `p ∣ m` ("The disjoint side").
* `disj_pad`: padding with zeros from `ν U₀` to `k` bits preserves disjointness.
* `testMat_sprLE` ("Spiky rank"): the test `T_p = [L(φ, ψ) mod p^e ∉ B_p]` over `𝔽_p` is a linear
  combination of at most `(S+1)^D` products of at most `D` bottom gates (Lemma 6.5(b) and (a) in the
  paper; here Lemma 3.8 for an arbitrary set of residues, `MAcc.pp_poly_gen`), so it is a sum of at
  most `((S+1)(m₀+2))^D` spiky matrices (`gateMat_sprLE`).
* `core` ("One prime power"): some `T_p` has at least `|E(G)|/r_m` nonzero entries, the induced
  matchings of `G` restrict to its support, and the cited bound gives
  `17ν - 2 log₂ r_m ≤ 2 D (log₂(S+1) + log₂(m₀+2))`. The paper has `18ν`; here
  `256(√2 - 1) ≥ 105` is used.
* `final_arith`, `thr_thm_modm_disj_holds` ("Conclusion"): `2^{k/(D U₀)} ≤ S + 1` for
  `k ≥ (166 D² + 2 r_m) U₀`, hence `c_m = 1/(2 D U₀)` works for the number `S` of bottom gates.
-/

open Finset MvPolynomial

namespace EpRigidity

namespace MDisj

open Classical

/-! ## The output gate with no `AND`/`OR` layers -/

/-- The integer input `L(x, y) = ∑_j a_j [g_j(x, y)]` of the output gate. -/
noncomputable def Lsum {k nb : ℕ} (bot : Fin nb → R1.BotGate k) (a : Fin nb → ℤ) (x y : BVec k) :
    ℤ :=
  ∑ j, a j * (if (bot j).val x y then 1 else 0)

theorem out_iff {k m : ℕ} (C : R1.ModCirc k 0 m) (x y : BVec k) :
    C.out x y ↔ ((Lsum C.bot (fun j => C.a (Sum.inl j)) x y : ℤ) : ZMod m) ∈ C.A := by
  have : IsEmpty (Fin C.na) := ⟨fun g => (C.lvl g).elim0⟩
  have h : (∑ j, (C.a j : ZMod m) * (if C.val x y j then (1 : ZMod m) else 0)) =
      ((Lsum C.bot (fun j => C.a (Sum.inl j)) x y : ℤ) : ZMod m) := by
    simp only [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    unfold Lsum
    push_cast
    rfl
  unfold R1.ModCirc.out
  rw [h]

/-- **The disjoint side.** In both cases of Theorem 6.14, `¬DISJ(x, y)` holds exactly when
`L(x, y) mod p^{v_p(m)} ∈ B_p` for every prime `p ∣ m`. -/
theorem normal_form {k m : ℕ} (C : R1.ModCirc k 0 m)
    (h : (IsCRTProduct m C.A ∧ ∀ x y, C.out x y ↔ ¬ DISJ x y) ∨
      (IsCRTProduct m C.Aᶜ ∧ ∀ x y, C.out x y ↔ DISJ x y)) :
    ∃ B : (p : ℕ) → Set (ZMod (p ^ m.factorization p)), ∀ x y, ¬ DISJ x y ↔
      ∀ p ∈ m.primeFactors,
        ((Lsum C.bot (fun j => C.a (Sum.inl j)) x y : ℤ) : ZMod (p ^ m.factorization p)) ∈ B p := by
  rcases h with ⟨⟨B, hB⟩, hout⟩ | ⟨⟨B, hB⟩, hout⟩
  · exact ⟨B, fun x y => (hout x y).symm.trans ((out_iff C x y).trans (hB _))⟩
  · exact ⟨B, fun x y => (not_congr (hout x y)).symm.trans ((not_congr (out_iff C x y)).trans
      ((Set.mem_compl_iff _ _).symm.trans (hB _)))⟩

/-! ## Padding -/

/-- Padding with zeros from `n` to `k` bits. -/
def pad {n k : ℕ} (x : BVec n) : BVec k := fun i => if h : (i : ℕ) < n then x ⟨i, h⟩ else 0

theorem pad_lt {n k : ℕ} (x : BVec n) (i : Fin k) (h : (i : ℕ) < n) : pad x i = x ⟨i, h⟩ :=
  dite_eq_left h

theorem pad_ge {n k : ℕ} (x : BVec n) (i : Fin k) (h : ¬ (i : ℕ) < n) : pad x i = 0 :=
  dite_eq_right h

theorem disj_pad {n k : ℕ} (hnk : n ≤ k) (x y : BVec n) :
    DISJ (pad (k := k) x) (pad y) ↔ DISJ x y := by
  constructor
  · intro h j hj
    have hj' : (j : ℕ) < k := lt_of_lt_of_le j.2 hnk
    refine h ⟨j, hj'⟩ ?_
    rw [pad_lt x ⟨j, hj'⟩ j.2, pad_lt y ⟨j, hj'⟩ j.2]
    exact hj
  · intro h i hi
    by_cases hlt : (i : ℕ) < n
    · rw [pad_lt x i hlt, pad_lt y i hlt] at hi
      exact h _ hi
    · rw [pad_ge x i hlt] at hi
      exact absurd hi.1 (by decide)

/-! ## Spiky rank of the tests -/

/-- The test `[L(Φ u, Ψ z) mod p^e ∉ B]` read through `Φ` and `Ψ`, over `𝔽_p`. -/
noncomputable def testMat {k nb : ℕ} (p e : ℕ) (bot : Fin nb → R1.BotGate k) (a : Fin nb → ℤ)
    (B : Set (ZMod (p ^ e))) {α β : Type*} (Φ : α → BVec k) (Ψ : β → BVec k) : α → β → ZMod p :=
  fun u z => if ((Lsum bot a (Φ u) (Ψ z) : ℤ) : ZMod (p ^ e)) ∈ B then 0 else 1

theorem testMat_eq_zero {k nb p e : ℕ} {bot : Fin nb → R1.BotGate k} {a : Fin nb → ℤ}
    {B : Set (ZMod (p ^ e))} {α β : Type*} {Φ : α → BVec k} {Ψ : β → BVec k} {u : α} {z : β}
    (h : ((Lsum bot a (Φ u) (Ψ z) : ℤ) : ZMod (p ^ e)) ∈ B) : testMat p e bot a B Φ Ψ u z = 0 :=
  ite_eq_left h

theorem testMat_eq_one {k nb p e : ℕ} {bot : Fin nb → R1.BotGate k} {a : Fin nb → ℤ}
    {B : Set (ZMod (p ^ e))} {α β : Type*} {Φ : α → BVec k} {Ψ : β → BVec k} {u : α} {z : β}
    (h : ((Lsum bot a (Φ u) (Ψ z) : ℤ) : ZMod (p ^ e)) ∉ B) : testMat p e bot a B Φ Ψ u z = 1 :=
  ite_eq_right h

/-- **Spiky rank of the tests.** If `|α| + |β| ≤ 2^n` and `p^e - 1 ≤ D`, the test matrix is a linear
combination of at most `(S+1)^D` products of at most `D` bottom gates, hence a sum of at most
`(S+1)^D (n+1)^D` spiky matrices. -/
theorem testMat_sprLE {p : ℕ} [Fact p.Prime] {k nb : ℕ} (e : ℕ) (bot : Fin nb → R1.BotGate k)
    (hbot : ∀ j, IsDisjGate (bot j)) (a : Fin nb → ℤ) (B : Set (ZMod (p ^ e))) {α β : Type*}
    [Fintype α] [Fintype β] (Φ : α → BVec k) (Ψ : β → BVec k) (n D : ℕ) (hn : 1 ≤ n)
    (hcard : Fintype.card α + Fintype.card β ≤ 2 ^ n) (hD : p ^ e - 1 ≤ D) :
    SprLE (testMat p e bot a B Φ Ψ) ((nb + 1) ^ D * (n + 1) ^ D) := by
  obtain ⟨P, hPd, hml, hPc, hev⟩ := MAcc.pp_poly_gen (p := p) e a B
  have hsupp : ∀ μ ∈ P.support, μ.support.card ≤ D := by
    intro μ hμ
    calc μ.support.card = ∑ j ∈ μ.support, 1 := by simp
      _ ≤ ∑ j ∈ μ.support, μ j := Finset.sum_le_sum fun j hj =>
          Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
      _ = μ.sum (fun _ e => e) := rfl
      _ ≤ P.totalDegree := le_totalDegree hμ
      _ ≤ D := hPd.trans hD
  have hterm : ∀ μ ∈ P.support, SprLE (fun u z => P.coeff μ * ∏ i ∈ μ.support,
      gateMat (K := ZMod p) (bot i) Φ Ψ u z) ((n + 1) ^ D) := fun μ hμ =>
    ((SprLE.prod μ.support (fun i => gateMat (K := ZMod p) (bot i) Φ Ψ)
      (fun i _ => gateMat_sprLE (bot i) (hbot i) Φ Ψ n hn hcard)).const_mul (P.coeff μ)).mono
      (Nat.pow_le_pow_right (by omega) (hsupp μ hμ))
  refine ((SprLE.sum P.support _ hterm).congr fun u z => ?_).mono
    (Nat.mul_le_mul_right _ (hPc.trans (Nat.pow_le_pow_right (by omega) hD)))
  let g : Fin nb → Fin 2 := fun j => if (bot j).val (Φ u) (Ψ z) then 1 else 0
  have hz := hev g
  rw [show ThmM.pt01 g = fun j => ((g j : ℕ) : ZMod p) from rfl,
    ThmM.eval_multilinear P hml g] at hz
  have hsum : (∑ j, a j * ((g j : ℕ) : ℤ)) = Lsum bot a (Φ u) (Ψ z) := by
    unfold Lsum
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [g]
    split_ifs <;> simp
  rw [hsum] at hz
  unfold testMat
  rw [← hz]
  refine Finset.sum_congr rfl fun μ _ => ?_
  congr 1
  have hiff : ∀ i, g i = 1 ↔ (bot i).val (Φ u) (Ψ z) := by
    intro i
    simp only [g]
    split_ifs with h <;> simp [h]
  by_cases h : ∀ i ∈ μ.support, (bot i).val (Φ u) (Ψ z)
  · have hall : ∀ i ∈ μ.support, g i = 1 := fun i hi => (hiff i).mpr (h i hi)
    rw [ite_eq_left hall]
    exact (Finset.prod_eq_one fun i hi => ite_eq_left (h i hi)).symm
  · push Not at h
    obtain ⟨i, hi, hni⟩ := h
    have hnall : ¬ ∀ i ∈ μ.support, g i = 1 := fun h' => hni ((hiff i).mp (h' i hi))
    rw [ite_eq_right hnall]
    exact (Finset.prod_eq_zero hi (ite_eq_right hni)).symm

/-! ## One prime power -/

theorem InducedMatchingColoring.mono {α β : Type*} {E E' : α → β → Prop} {C : ℕ}
    (h : InducedMatchingColoring E C) (hE : ∀ x y, E' x y → E x y) :
    InducedMatchingColoring E' C := by
  obtain ⟨col, hcol⟩ := h
  refine ⟨col, fun x y x' y' h1 h2 hc hne => ?_⟩
  obtain ⟨hx, hy, hxy⟩ := hcol x y x' y' (hE x y h1) (hE x' y' h2) hc hne
  exact ⟨hx, hy, fun h3 => hxy (hE x y' h3)⟩

/-- The cited bound, with the support of `M` given as any finset with the same members. -/
theorem williams_apply {ν U₀ : ℕ} {φ ψ : Fin (2 ^ (256 * ν)) → BVec (ν * U₀)}
    (hW : ∀ (p : ℕ) [Fact p.Prime] (M : Fin (2 ^ (256 * ν)) → Fin (2 ^ (256 * ν)) → ZMod p)
        (C' r : ℕ), (∀ x z, M x z ≠ 0 → DISJ (φ x) (ψ z)) →
        (∃ x z, M x z ≠ 0) → InducedMatchingColoring (fun x z => M x z ≠ 0) C' → SprLE M r →
        256 * ν * (Real.sqrt 2 - 1) -
            2 * Real.logb 2 (((2 : ℝ) ^ (256 * ν)) ^ 2 /
              ((univ.filter fun q : Fin (2 ^ (256 * ν)) × Fin (2 ^ (256 * ν)) =>
                M q.1 q.2 ≠ 0).card : ℝ)) -
            Real.logb 2 ((C' : ℝ) / 2 ^ (256 * ν)) ≤
          2 * Real.logb 2 r)
    (p : ℕ) [Fact p.Prime] (M : Fin (2 ^ (256 * ν)) → Fin (2 ^ (256 * ν)) → ZMod p) (C' r : ℕ)
    (hsupp : ∀ x z, M x z ≠ 0 → DISJ (φ x) (ψ z)) (hne : ∃ x z, M x z ≠ 0)
    (hcol : InducedMatchingColoring (fun x z => M x z ≠ 0) C')
    (hspr : SprLE M r) (S : Finset (Fin (2 ^ (256 * ν)) × Fin (2 ^ (256 * ν))))
    (hS : ∀ q, q ∈ S ↔ M q.1 q.2 ≠ 0) :
    256 * ν * (Real.sqrt 2 - 1) - 2 * Real.logb 2 (((2 : ℝ) ^ (256 * ν)) ^ 2 / (S.card : ℝ)) -
        Real.logb 2 ((C' : ℝ) / 2 ^ (256 * ν)) ≤ 2 * Real.logb 2 r := by
  have h := hW p M C' r hsupp hne hcol hspr
  have hSeq : (univ.filter fun q : Fin (2 ^ (256 * ν)) × Fin (2 ^ (256 * ν)) =>
      M q.1 q.2 ≠ 0) = S :=
    Finset.ext fun q => by rw [Finset.mem_filter, hS]; simp
  rw [hSeq] at h
  exact h

/-- **One prime power.** For `ν ≥ 1` with `ν U₀ ≤ k`, the cited bound applied to one of the tests
gives `17ν - 2 log₂ r_m ≤ 2 D (log₂(S+1) + log₂(m₀+2))`, where `S` is the number of bottom
gates, `m₀ = 256ν` and `D = D(m)`. -/
theorem core {U₀ ν k nb m : ℕ} (hm : 2 ≤ m) (hν : 1 ≤ ν) (hνk : ν * U₀ ≤ k)
    (φ ψ : Fin (2 ^ (256 * ν)) → BVec (ν * U₀)) (CG : ℕ)
    (E : Finset (Fin (2 ^ (256 * ν)) × Fin (2 ^ (256 * ν))))
    (hEm : ∀ q, q ∈ E ↔ DISJ (φ q.1) (ψ q.2))
    (hE : ((2 : ℝ) ^ (256 * ν)) ^ 2 ≤ 2 ^ (36 * ν) * (E.card : ℝ))
    (hcol : InducedMatchingColoring (fun x z => DISJ (φ x) (ψ z)) CG)
    (hCG : (CG : ℝ) ≤ 2 ^ (256 * ν) * 2 ^ (16 * ν))
    (hW : ∀ (p : ℕ) [Fact p.Prime] (M : Fin (2 ^ (256 * ν)) → Fin (2 ^ (256 * ν)) → ZMod p)
        (C' r : ℕ), (∀ x z, M x z ≠ 0 → DISJ (φ x) (ψ z)) →
        (∃ x z, M x z ≠ 0) → InducedMatchingColoring (fun x z => M x z ≠ 0) C' → SprLE M r →
        ∀ S : Finset (Fin (2 ^ (256 * ν)) × Fin (2 ^ (256 * ν))), (∀ q, q ∈ S ↔ M q.1 q.2 ≠ 0) →
        256 * ν * (Real.sqrt 2 - 1) - 2 * Real.logb 2 (((2 : ℝ) ^ (256 * ν)) ^ 2 / (S.card : ℝ)) -
          Real.logb 2 ((C' : ℝ) / 2 ^ (256 * ν)) ≤ 2 * Real.logb 2 r)
    (bot : Fin nb → R1.BotGate k) (hbot : ∀ j, IsDisjGate (bot j)) (a : Fin nb → ℤ)
    (B : (p : ℕ) → Set (ZMod (p ^ m.factorization p)))
    (hB : ∀ x y, ¬ DISJ x y ↔ ∀ p ∈ m.primeFactors,
      ((Lsum bot a x y : ℤ) : ZMod (p ^ m.factorization p)) ∈ B p) :
    17 * (ν : ℝ) - 2 * Real.logb 2 m.primeFactors.card ≤
      2 * ((Dm m : ℝ) * Real.logb 2 ((nb : ℝ) + 1) + (Dm m : ℝ) * Real.logb 2 (256 * ν + 2)) := by
  let Φ : Fin (2 ^ (256 * ν)) → BVec k := fun u => pad (φ u)
  let Ψ : Fin (2 ^ (256 * ν)) → BVec k := fun z => pad (ψ z)
  have hdisj : ∀ u z, DISJ (Φ u) (Ψ z) ↔ DISJ (φ u) (ψ z) := fun u z => disj_pad hνk _ _
  -- each test vanishes off the edges, and each edge has a nonzero test
  have hT0 : ∀ p ∈ m.primeFactors, ∀ u z,
      testMat p (m.factorization p) bot a (B p) Φ Ψ u z ≠ 0 → DISJ (φ u) (ψ z) := by
    intro p hp u z h
    rw [← hdisj]
    by_contra hc
    exact h (testMat_eq_zero ((hB _ _).mp hc p hp))
  have hT1 : ∀ u z, DISJ (φ u) (ψ z) →
      ∃ p ∈ m.primeFactors, testMat p (m.factorization p) bot a (B p) Φ Ψ u z ≠ 0 := by
    intro u z h
    rw [← hdisj] at h
    have h' : ¬ ∀ p ∈ m.primeFactors,
        ((Lsum bot a (Φ u) (Ψ z) : ℤ) : ZMod (p ^ m.factorization p)) ∈ B p :=
      fun h'' => ((hB _ _).mpr h'') h
    push Not at h'
    obtain ⟨p, hp, hnot⟩ := h'
    have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    have h1 : testMat p (m.factorization p) bot a (B p) Φ Ψ u z = 1 := testMat_eq_one hnot
    exact ⟨p, hp, by rw [h1]; exact one_ne_zero⟩
  -- pigeonhole over the primes
  let S : ℕ → Finset (Fin (2 ^ (256 * ν)) × Fin (2 ^ (256 * ν))) := fun p =>
    univ.filter fun q => testMat p (m.factorization p) bot a (B p) Φ Ψ q.1 q.2 ≠ 0
  have hsub : E ⊆ m.primeFactors.biUnion S := by
    intro q hq
    obtain ⟨p, hp, hTp⟩ := hT1 q.1 q.2 ((hEm q).mp hq)
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTp⟩⟩
  have hsum : E.card ≤ ∑ p ∈ m.primeFactors, (S p).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  obtain ⟨p, hp, hpS⟩ : ∃ p ∈ m.primeFactors, E.card ≤ m.primeFactors.card * (S p).card := by
    by_contra hc
    push Not at hc
    have h2 := Finset.sum_lt_sum_of_nonempty (Nat.nonempty_primeFactors.mpr (by omega)) hc
    rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at h2
    exact lt_irrefl _ (lt_of_lt_of_le h2 (Nat.mul_le_mul_left _ hsum))
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  -- the hypotheses of the cited bound for `T_p`
  have hN0 : (0 : ℝ) < ((2 : ℝ) ^ (256 * ν)) ^ 2 := by positivity
  have hEpos : 0 < E.card := by
    rcases Nat.eq_zero_or_pos E.card with h0 | h0
    · rw [h0, Nat.cast_zero, mul_zero] at hE
      linarith
    · exact h0
  have hSpos : 0 < (S p).card := by
    rcases Nat.eq_zero_or_pos (S p).card with h0 | h0
    · rw [h0, mul_zero] at hpS
      omega
    · exact h0
  obtain ⟨q, hq⟩ := Finset.card_pos.mp hSpos
  have hne : ∃ x z, testMat p (m.factorization p) bot a (B p) Φ Ψ x z ≠ 0 :=
    ⟨q.1, q.2, (Finset.mem_filter.mp hq).2⟩
  have hcol' : InducedMatchingColoring
      (fun x z => testMat p (m.factorization p) bot a (B p) Φ Ψ x z ≠ 0) CG :=
    hcol.mono fun x z h => hT0 p hp x z h
  have hspr : SprLE (testMat p (m.factorization p) bot a (B p) Φ Ψ)
      ((nb + 1) ^ Dm m * (256 * ν + 2) ^ Dm m) :=
    testMat_sprLE (m.factorization p) bot hbot a (B p) Φ Ψ (256 * ν + 1) (Dm m) (by omega)
      (by rw [Fintype.card_fin, pow_succ]; omega) (ThmM.primePow_le_Dm m p hp)
  have key := hW p _ CG _ (fun x z h => hT0 p hp x z h) hne hcol' hspr (S p)
    (fun q => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ q)))
  -- the support of `T_p`: `log₂(N²/|supp|) ≤ 36ν + log₂ r_m`
  have hSr : (0 : ℝ) < (S p).card := by exact_mod_cast hSpos
  have hrm : (0 : ℝ) < m.primeFactors.card := by
    exact_mod_cast ThmM.primeFactors_card_pos m hm
  have h36 : (0 : ℝ) < 2 ^ (36 * ν) := by positivity
  have hΛ : Real.logb 2 (((2 : ℝ) ^ (256 * ν)) ^ 2 / (S p).card) ≤
      36 * ν + Real.logb 2 m.primeFactors.card := by
    have h1 : ((2 : ℝ) ^ (256 * ν)) ^ 2 / (S p).card ≤ 2 ^ (36 * ν) * m.primeFactors.card := by
      rw [div_le_iff₀ hSr]
      have h2 : (E.card : ℝ) ≤ m.primeFactors.card * (S p).card := by exact_mod_cast hpS
      calc ((2 : ℝ) ^ (256 * ν)) ^ 2 ≤ 2 ^ (36 * ν) * (E.card : ℝ) := hE
        _ ≤ 2 ^ (36 * ν) * (m.primeFactors.card * (S p).card) :=
          mul_le_mul_of_nonneg_left h2 h36.le
        _ = 2 ^ (36 * ν) * m.primeFactors.card * (S p).card := by ring
    calc Real.logb 2 (((2 : ℝ) ^ (256 * ν)) ^ 2 / (S p).card)
        ≤ Real.logb 2 (2 ^ (36 * ν) * m.primeFactors.card) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
      _ = 36 * ν + Real.logb 2 m.primeFactors.card := by
          rw [Real.logb_mul h36.ne' hrm.ne', Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
          push_cast
          ring
  -- the colouring: `log₂(C/N) ≤ 16ν`
  have hΓ : Real.logb 2 ((CG : ℝ) / 2 ^ (256 * ν)) ≤ 16 * ν := by
    rcases Nat.eq_zero_or_pos CG with h0 | h0
    · rw [h0, Nat.cast_zero, zero_div, Real.logb_zero]
      positivity
    · have hNpos : (0 : ℝ) < 2 ^ (256 * ν) := by positivity
      have h1 : (CG : ℝ) / 2 ^ (256 * ν) ≤ 2 ^ (16 * ν) := by
        rw [div_le_iff₀ hNpos]
        calc (CG : ℝ) ≤ 2 ^ (256 * ν) * 2 ^ (16 * ν) := hCG
          _ = 2 ^ (16 * ν) * 2 ^ (256 * ν) := mul_comm _ _
      have hCpos : (0 : ℝ) < (CG : ℝ) / 2 ^ (256 * ν) := by
        have : (0 : ℝ) < CG := by exact_mod_cast h0
        positivity
      calc Real.logb 2 ((CG : ℝ) / 2 ^ (256 * ν)) ≤ Real.logb 2 (2 ^ (16 * ν)) :=
            Real.logb_le_logb_of_le (by norm_num) hCpos h1
        _ = 16 * ν := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
            push_cast
            ring
  -- `256 (√2 - 1) ≥ 105`
  have hsqrt : (105 : ℝ) * ν ≤ 256 * ν * (Real.sqrt 2 - 1) := by
    have h1 : (361 / 256 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    have : (0 : ℝ) ≤ ν := Nat.cast_nonneg ν
    nlinarith
  -- `log₂ spr ≤ D (log₂(S+1) + log₂(m₀+2))`
  have hR : Real.logb 2 ((((nb + 1) ^ Dm m * (256 * ν + 2) ^ Dm m : ℕ)) : ℝ) =
      (Dm m : ℝ) * Real.logb 2 ((nb : ℝ) + 1) + (Dm m : ℝ) * Real.logb 2 (256 * ν + 2) := by
    have h1 : ((nb : ℝ) + 1) ^ Dm m ≠ 0 := by positivity
    have h2 : ((256 : ℝ) * ν + 2) ^ Dm m ≠ 0 := by positivity
    push_cast
    rw [Real.logb_mul h1 h2, Real.logb_pow, Real.logb_pow]
  linarith [key, hΛ, hΓ, hsqrt, hR]

/-! ## Conclusion -/

/-- **Conclusion.** For `ν ≥ 166 D² + 2 r_m`, the inequality of `core` gives
`ν + 1 ≤ D log₂(S+1)`. -/
theorem final_arith (D rm ν : ℕ) (hD : 1 ≤ D) (hrm : 1 ≤ rm) (hν : 166 * D ^ 2 + 2 * rm ≤ ν)
    (y : ℝ) (h : 17 * (ν : ℝ) - 2 * Real.logb 2 rm ≤
      2 * ((D : ℝ) * y + (D : ℝ) * Real.logb 2 (256 * ν + 2))) :
    (ν : ℝ) + 1 ≤ D * y := by
  have hD2 : 1 ≤ D ^ 2 := Nat.one_le_pow _ _ hD
  have hν1 : (1 : ℝ) ≤ ν := by exact_mod_cast (show 1 ≤ ν by omega)
  have hνr : (166 : ℝ) * D ^ 2 + 2 * rm ≤ ν := by exact_mod_cast hν
  have hρ : Real.logb 2 rm ≤ rm := by
    have h1 : (rm : ℝ) ≤ 2 ^ rm := by exact_mod_cast Nat.lt_two_pow_self.le
    have h2 : (0 : ℝ) < rm := by exact_mod_cast hrm
    calc Real.logb 2 rm ≤ Real.logb 2 (2 ^ rm) := Real.logb_le_logb_of_le (by norm_num) h2 h1
      _ = rm := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hx0 : (0 : ℝ) < 256 * ν + 2 := by positivity
  have hlog : Real.log (256 * ν + 2) ≤ 2 * Real.sqrt (256 * ν + 2) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx0)
    rw [Real.log_sqrt hx0.le] at h1
    linarith
  have hℓ : Real.logb 2 (256 * ν + 2) ≤ 3 * Real.sqrt (256 * ν + 2) := by
    have h2 := Real.log_two_gt_d9
    rw [← Real.log_div_log, div_le_iff₀ (by linarith)]
    nlinarith [Real.sqrt_nonneg (256 * (ν : ℝ) + 2)]
  have hsq : (D : ℝ) * Real.sqrt (256 * ν + 2) ≤ 5 / 4 * ν := by
    have h1 : (D : ℝ) * Real.sqrt (256 * ν + 2) = Real.sqrt ((D : ℝ) ^ 2 * (256 * ν + 2)) := by
      rw [Real.sqrt_mul (sq_nonneg (D : ℝ)), Real.sqrt_sq (Nat.cast_nonneg D)]
    have h166 : (166 : ℝ) * D ^ 2 ≤ ν := by
      have : (0 : ℝ) ≤ rm := Nat.cast_nonneg rm
      linarith
    have h2 : (D : ℝ) ^ 2 * (256 * ν + 2) ≤ (5 / 4 * ν) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right h166 (Nat.cast_nonneg ν : (0 : ℝ) ≤ ν)]
    rw [h1]
    calc Real.sqrt ((D : ℝ) ^ 2 * (256 * ν + 2)) ≤ Real.sqrt ((5 / 4 * ν) ^ 2) :=
          Real.sqrt_le_sqrt h2
      _ = 5 / 4 * ν := Real.sqrt_sq (by positivity)
  have hDℓ := mul_le_mul_of_nonneg_left hℓ (Nat.cast_nonneg D : (0 : ℝ) ≤ D)
  nlinarith [sq_nonneg (D : ℝ)]

/-- **Theorem 6.14** (arXiv:2612.00720v7), parts (a) and (b), from the cited bound
`WilliamsDisjSpr`. -/
theorem thr_thm_modm_disj_holds : thr_thm_modm_disj := by
  intro hW m hm
  obtain ⟨U₀, hU₀, hW⟩ := hW
  have hD : 1 ≤ Dm m := ThmM.Dm_pos m hm
  have hrm : 1 ≤ m.primeFactors.card := ThmM.primeFactors_card_pos m hm
  refine ⟨1 / (2 * (Dm m : ℝ) * U₀), by positivity,
    (166 * Dm m ^ 2 + 2 * m.primeFactors.card) * U₀, fun k hk C hbot hC => ?_⟩
  have hU : 0 < U₀ := by omega
  have hν0 : 166 * Dm m ^ 2 + 2 * m.primeFactors.card ≤ k / U₀ :=
    (Nat.le_div_iff_mul_le hU).mpr hk
  have hD2 : 1 ≤ Dm m ^ 2 := Nat.one_le_pow _ _ hD
  have hν1 : 1 ≤ k / U₀ := by omega
  have hνk : k / U₀ * U₀ ≤ k := Nat.div_mul_le_self k U₀
  obtain ⟨φ, ψ, CG, hE, hcol, hCG, hW'⟩ := hW (k / U₀) hν1
  obtain ⟨B, hB⟩ := normal_form C hC
  have hcore := core hm hν1 hνk φ ψ CG _ (fun q => by simp) hE hcol hCG
    (williams_apply hW') C.bot hbot (fun j => C.a (Sum.inl j)) B hB
  have hfin := final_arith (Dm m) m.primeFactors.card (k / U₀) hD hrm hν0
    (Real.logb 2 ((C.nb : ℝ) + 1)) hcore
  have hk' : (k : ℝ) ≤ (((k / U₀ : ℕ) : ℝ) + 1) * U₀ := by
    have h := Nat.lt_div_mul_add (a := k) hU
    have h' : k ≤ (k / U₀ + 1) * U₀ := by
      rw [add_mul, one_mul]
      exact h.le
    exact_mod_cast h'
  have hck : 1 / ((Dm m : ℝ) * U₀) * k ≤ Real.logb 2 ((C.nb : ℝ) + 1) := by
    have hDU : (0 : ℝ) < (Dm m : ℝ) * U₀ := by positivity
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hDU]
    have h1 := mul_le_mul_of_nonneg_right hfin (Nat.cast_nonneg U₀ : (0 : ℝ) ≤ U₀)
    nlinarith
  have hle : (2 : ℝ) ^ (1 / ((Dm m : ℝ) * U₀) * k) ≤ (C.nb : ℝ) + 1 :=
    calc (2 : ℝ) ^ (1 / ((Dm m : ℝ) * U₀) * k) ≤ 2 ^ Real.logb 2 ((C.nb : ℝ) + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hck
      _ = (C.nb : ℝ) + 1 := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
  -- halve the constant: `t = 2^{k/(2DU₀)} ≥ 2` and `t² ≤ S + 1` give `t ≤ S`
  have h2DU : 2 * Dm m * U₀ ≤ k := le_trans (Nat.mul_le_mul_right _ (by nlinarith)) hk
  have hck1 : (1 : ℝ) ≤ 1 / (2 * (Dm m : ℝ) * U₀) * k := by
    have hpos : (0 : ℝ) < 2 * (Dm m : ℝ) * U₀ := by positivity
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hpos, one_mul]
    exact_mod_cast h2DU
  have ht2 : (2 : ℝ) ≤ 2 ^ (1 / (2 * (Dm m : ℝ) * U₀) * k) :=
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hck1
  have hsq : ((2 : ℝ) ^ (1 / (2 * (Dm m : ℝ) * U₀) * k)) ^ 2 =
      2 ^ (1 / ((Dm m : ℝ) * U₀) * k) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    have hDU : (Dm m : ℝ) * U₀ ≠ 0 := by positivity
    field_simp
    push_cast
    ring
  nlinarith [mul_nonneg (sub_nonneg.mpr ht2)
    (by positivity : (0 : ℝ) ≤ 2 ^ (1 / (2 * (Dm m : ℝ) * U₀) * k))]

end MDisj

end EpRigidity
