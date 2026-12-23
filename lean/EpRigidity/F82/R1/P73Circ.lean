import EpRigidity.F82.R1.P73Lucas

/-!
# Proposition 7.3 and the accepting-set upper bounds of Remark 7.4 (Section 7)

Proposition 7.3: "Let `m ≥ 2`, and let every prime factor of `q` divide `m`. Then `IP_q` is computed by a
`MOD_m^A` gate, with `A` a product under the Chinese remainder theorem, above at most `(k+1)^{q-1} + 1` AND
gates of fan-in at most `2(q-1)`. If `q ∣ m`, the `k` gates `x_i ∧ y_i` suffice."

Remark 7.4: "In Proposition 7.3 the accepting set can be `{0}`: if `q ∣ m`, give each gate the multiplicity
`m/q`, and in general use Remark 3.4(a). With accepting set `ℤ_m ∖ {0}`, polynomial size suffices when
`q = p_i^a` is a power of a prime `p_i` dividing `m`: with `P` an integer lift of the Lucas polynomial for
`[w ≡ 0 (mod p_i^a)]` ..., the input ... is nonzero modulo `m` exactly when `w ≡ 0 (mod p_i^a)`."

The circuits are `ModCirc k 0 m`, i.e. circuits of the class `MOD_m^A ∘ AC⁰_d ∘ 𝒢` of Theorem 7.1 with
`d = 0`, whose bottom gates are AND gates `⋀_{i ∈ T}(x_i ∧ y_i)` (rectangles, `andGate`), so that the upper
and lower bounds refer to the same model.  `IsModAnd F` says that the output gate reads only bottom gates and
that each bottom gate is the conjunction of at most `F` input bits.  (Remark 7.4's first sentence, a
linear-size `MOD_m ∘ AND_2` circuit for `f_r` when `r ∣ m`, is in `P74fR.lean`.)

* `rem74_zero`: accepting set `{0}`, at most `(k+1)^{q-1}` AND gates of fan-in at most `2(q-1)`
  (multiplicities `∑_{p ∣ q} (m/p) c_p(T)` from the Lucas coefficients, `crt_comb`).
* `prop73`: Proposition 7.3 (`{0}` is a product under the Chinese remainder theorem).
* `prop73_dvd`: if `q ∣ m`, the `k` gates `x_i ∧ y_i` with multiplicity `m/q` and accepting set `{0}`.
* `rem74_compl`: accepting set `ℤ_m ∖ {0}` for `q = p^f`, `p ∣ m` prime (multiplicities
  `(m/p)([T = ∅] - c(T))`, the constant gate being the AND of no inputs).
-/

namespace EpRigidity.R1

open Finset

theorem fin2_cases : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide

/-- The AND gate `⋀_{i ∈ T} (x_i ∧ y_i)`, a rectangle; for `T = ∅` it is the constant `1`. -/
def andGate {n : ℕ} (T : Finset (Fin n)) : BotGate n :=
  .rect {x | ∀ i ∈ T, x i = 1} {y | ∀ i ∈ T, y i = 1}

/-- `g` is an AND gate of fan-in at most `F`: it computes the conjunction of the input bits `x_i`, `i ∈ S`,
and `y_i`, `i ∈ T`, for some `S, T` with `|S| + |T| ≤ F`. -/
def BotGate.IsAndGate {n : ℕ} (F : ℕ) (g : BotGate n) : Prop :=
  ∃ S T : Finset (Fin n), S.card + T.card ≤ F ∧
    ∀ x y, g.val x y ↔ (∀ i ∈ S, x i = 1) ∧ (∀ i ∈ T, y i = 1)

/-- `C` is a `MOD_m^A ∘ AND` circuit with AND gates of fan-in at most `F`: the output gate reads only bottom
gates (there are no AND/OR gates), and every bottom gate is an AND gate of fan-in at most `F`. -/
def ModCirc.IsModAnd {n d m : ℕ} (C : ModCirc n d m) (F : ℕ) : Prop :=
  C.na = 0 ∧ ∀ j, (C.bot j).IsAndGate F

/-- The `MOD_m^A ∘ AND` circuit with one AND gate `⋀_{i ∈ T}(x_i ∧ y_i)` of multiplicity `c T` for each
`T ∈ Ts`. -/
noncomputable def andCirc {k m : ℕ} (Ts : Finset (Finset (Fin k))) (c : Finset (Fin k) → ℤ)
    (A : Set (ZMod m)) : ModCirc k 0 m where
  nb := Ts.card
  bot j := andGate (Ts.equivFin.symm j).1
  na := 0
  lvl g := g.elim0
  isAnd g := g.elim0
  inB g := g.elim0
  inA g := g.elim0
  inA_lt g := g.elim0
  a := Sum.elim (fun j => c (Ts.equivFin.symm j).1) (fun g => g.elim0)
  A := A

theorem andCirc_Lint {k m : ℕ} (Ts : Finset (Finset (Fin k))) (c : Finset (Fin k) → ℤ)
    (A : Set (ZMod m)) (x y : BVec k) :
    (andCirc Ts c A).Lint x y = ∑ T ∈ Ts, c T * (if ∀ i ∈ T, x i = 1 ∧ y i = 1 then 1 else 0) := by
  unfold ModCirc.Lint
  rw [Fintype.sum_sum_type]
  have h0 : ∀ F : Fin (andCirc Ts c A).na → ℤ, ∑ g, F g = 0 :=
    fun F => Finset.sum_eq_zero fun g _ => g.elim0
  rw [h0, add_zero, ← Finset.sum_coe_sort Ts]
  refine Fintype.sum_equiv Ts.equivFin.symm _ _ fun j => ?_
  have hval : (andCirc Ts c A).val x y (Sum.inl j) ↔
      ∀ i ∈ (Ts.equivFin.symm j).1, x i = 1 ∧ y i = 1 := by
    show (∀ i ∈ (Ts.equivFin.symm j).1, x i = 1) ∧ (∀ i ∈ (Ts.equivFin.symm j).1, y i = 1) ↔ _
    exact ⟨fun h i hi => ⟨h.1 i hi, h.2 i hi⟩,
      fun h => ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩⟩
  have ha : (andCirc Ts c A).a (Sum.inl j) = c (Ts.equivFin.symm j).1 := rfl
  rw [ha]
  by_cases hT : ∀ i ∈ (Ts.equivFin.symm j).1, x i = 1 ∧ y i = 1
  · rw [ite_eq_left (hval.mpr hT), ite_eq_left hT]
  · rw [ite_eq_right (fun h => hT (hval.mp h)), ite_eq_right hT]

theorem andCirc_out {k m : ℕ} (Ts : Finset (Finset (Fin k))) (c : Finset (Fin k) → ℤ)
    (A : Set (ZMod m)) (x y : BVec k) :
    (andCirc Ts c A).out x y ↔
      ((∑ T ∈ Ts, c T * (if ∀ i ∈ T, x i = 1 ∧ y i = 1 then 1 else 0) : ℤ) : ZMod m) ∈ A := by
  unfold ModCirc.out
  rw [ModCirc.out_sum_eq, andCirc_Lint]
  exact Iff.rfl

theorem andCirc_InG {k m : ℕ} (Ts : Finset (Finset (Fin k))) (c : Finset (Fin k) → ℤ)
    (A : Set (ZMod m)) (c₀ : ℕ) : (andCirc Ts c A).InG c₀ :=
  fun _ => trivial

theorem andCirc_size {k m : ℕ} (Ts : Finset (Finset (Fin k))) (c : Finset (Fin k) → ℤ)
    (A : Set (ZMod m)) : (andCirc Ts c A).size = Ts.card + 1 := rfl

theorem andCirc_isModAnd {k m : ℕ} (Ts : Finset (Finset (Fin k))) (c : Finset (Fin k) → ℤ)
    (A : Set (ZMod m)) {D : ℕ} (hTs : ∀ T ∈ Ts, T.card ≤ D) : (andCirc Ts c A).IsModAnd (2 * D) := by
  refine ⟨rfl, fun j => ?_⟩
  have hT := hTs _ (Ts.equivFin.symm j).2
  exact ⟨(Ts.equivFin.symm j).1, (Ts.equivFin.symm j).1, by omega, fun x y => Iff.rfl⟩

/-- `z_i = x_i ∧ y_i`: its sum is `⟨x, y⟩`. -/
theorem and_bits {k : ℕ} (x y : BVec k) :
    ∃ z : Fin k → Fin 2, (∀ i, z i = 1 ↔ x i = 1 ∧ y i = 1) ∧ ∑ i, (z i : ℕ) = ip x y := by
  refine ⟨fun i => if x i = 1 ∧ y i = 1 then 1 else 0, fun i => ?_, ?_⟩
  · show (if x i = 1 ∧ y i = 1 then (1 : Fin 2) else 0) = 1 ↔ _
    by_cases h : x i = 1 ∧ y i = 1
    · rw [ite_eq_left h]
      exact ⟨fun _ => h, fun _ => rfl⟩
    · rw [ite_eq_right h]
      exact ⟨fun h0 => absurd h0 (by decide), fun h1 => absurd h1 h⟩
  · unfold ip
    refine Finset.sum_congr rfl fun i _ => ?_
    show ((if x i = 1 ∧ y i = 1 then (1 : Fin 2) else 0 : Fin 2) : ℕ) = (x i : ℕ) * (y i : ℕ)
    rcases fin2_cases (x i) with hx | hx <;> rcases fin2_cases (y i) with hy | hy <;>
      (rw [hx, hy]; decide)

/-- **Remark 7.4, accepting set `{0}`** (via Remark 3.4(a)): if every prime factor of `q` divides `m`,
`IP_q` is computed by `[∑_T a_T ⋀_{i ∈ T}(x_i ∧ y_i) ≡ 0 (mod m)]` with at most `(k+1)^{q-1}` AND gates of
fan-in at most `2(q-1)`. -/
theorem rem74_zero (m q : ℕ) (hm : 2 ≤ m) (hq : 2 ≤ q) (hqm : ∀ p ∈ q.primeFactors, p ∣ m) (k : ℕ) :
    ∃ C : ModCirc k 0 m, C.A = {0} ∧ C.IsModAnd (2 * (q - 1)) ∧ C.nb ≤ (k + 1) ^ (q - 1) ∧
      (∀ c₀, C.InG c₀) ∧ ∀ x y : BVec k, C.out x y ↔ IPq q x y := by
  have hL : ∀ p : ℕ, ∃ c : Finset (Fin k) → ℤ, p ∈ q.primeFactors → ∀ z : Fin k → Fin 2,
      ((∑ T ∈ smallSets k (q - 1), c T * (if ∀ i ∈ T, z i = 1 then 1 else 0) : ℤ) : ZMod p) =
        if p ^ q.factorization p ∣ ∑ i, (z i : ℕ) then 0 else 1 := by
    intro p
    by_cases hp : p ∈ q.primeFactors
    · have hpF : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      have hD : p ^ q.factorization p - 1 ≤ q - 1 :=
        Nat.sub_le_sub_right (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd q p)) 1
      obtain ⟨c, hc⟩ := lucas_coeffs p (q.factorization p) k (q - 1) hD
      exact ⟨c, fun _ => hc⟩
    · exact ⟨fun _ => 0, fun h => absurd h hp⟩
  choose c hc using hL
  refine ⟨andCirc (smallSets k (q - 1)) (fun T => ∑ p ∈ q.primeFactors, ((m / p : ℕ) : ℤ) * c p T) {0},
    rfl, andCirc_isModAnd _ _ _ (fun T hT => mem_smallSets.mp hT), card_smallSets k (q - 1),
    fun c₀ => andCirc_InG _ _ _ c₀, fun x y => ?_⟩
  obtain ⟨z, hzi, hzw⟩ := and_bits x y
  rw [andCirc_out, Set.mem_singleton_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
  -- regroup by primes
  have hsum : (∑ T ∈ smallSets k (q - 1), (∑ p ∈ q.primeFactors, ((m / p : ℕ) : ℤ) * c p T) *
      (if ∀ i ∈ T, x i = 1 ∧ y i = 1 then 1 else 0)) =
      ∑ p ∈ q.primeFactors, ((m / p : ℕ) : ℤ) *
        ∑ T ∈ smallSets k (q - 1), c p T * (if ∀ i ∈ T, z i = 1 then 1 else 0) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (s := smallSets k (q - 1))]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun T _ => ?_
    have hiff : (∀ i ∈ T, x i = 1 ∧ y i = 1) ↔ (∀ i ∈ T, z i = 1) :=
      ⟨fun h i hi => (hzi i).mpr (h i hi), fun h i hi => (hzi i).mp (h i hi)⟩
    by_cases hT : ∀ i ∈ T, x i = 1 ∧ y i = 1
    · rw [ite_eq_left hT, ite_eq_left (hiff.mp hT)]
      ring
    · rw [ite_eq_right hT, ite_eq_right (fun h => hT (hiff.mpr h))]
      ring
  have hN : ∀ p ∈ q.primeFactors,
      (((∑ T ∈ smallSets k (q - 1), c p T * (if ∀ i ∈ T, z i = 1 then 1 else 0) : ℤ)) : ZMod p) =
        if p ^ q.factorization p ∣ ip x y then 0 else 1 := by
    intro p hp
    rw [← hzw]
    exact hc p hp z
  rw [hsum, crt_comb (by omega) (by omega) hqm _ hN]
  exact ⟨Nat.mod_eq_zero_of_dvd, Nat.dvd_of_mod_eq_zero⟩

/-- **Proposition 7.3.**  If every prime factor of `q` divides `m`, then `IP_q` on `{0,1}^k × {0,1}^k` is
computed by a `MOD_m^A` gate, with `A` a product under the Chinese remainder theorem, above at most
`(k+1)^{q-1} + 1` AND gates of fan-in at most `2(q-1)`.  Its bottom gates are rectangles, so the circuit lies
in the class `MOD_m^A ∘ AC⁰_0 ∘ 𝒢` of the lower bounds for every literal exponent `c₀`. -/
theorem prop73 (m q : ℕ) (hm : 2 ≤ m) (hq : 2 ≤ q) (hqm : ∀ p : ℕ, p.Prime → p ∣ q → p ∣ m)
    (k : ℕ) :
    ∃ C : ModCirc k 0 m, IsCRTProduct m C.A ∧ C.IsModAnd (2 * (q - 1)) ∧
      C.nb ≤ (k + 1) ^ (q - 1) + 1 ∧ (∀ c₀, C.InG c₀) ∧ ∀ x y : BVec k, C.out x y ↔ IPq q x y := by
  obtain ⟨C, hA, hAnd, hnb, hG, hout⟩ := rem74_zero m q hm hq
    (fun p hp => hqm p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)) k
  refine ⟨C, ?_, hAnd, hnb.trans (Nat.le_succ _), hG, hout⟩
  rw [hA]
  exact isCRTProduct_zero (by omega)

theorem andGate_singleton_val {n : ℕ} (j : Fin n) (x y : BVec n) :
    (andGate {j}).val x y ↔ x j = 1 ∧ y j = 1 := by
  show (∀ i ∈ ({j} : Finset (Fin n)), x i = 1) ∧ (∀ i ∈ ({j} : Finset (Fin n)), y i = 1) ↔ _
  simp only [Finset.mem_singleton, forall_eq]

/-- The circuit `[(m/q) ∑_i (x_i ∧ y_i) mod m ∈ {0}]`: bottom gate `i` is `x_i ∧ y_i`. -/
noncomputable def dotCirc (k m q : ℕ) : ModCirc k 0 m where
  nb := k
  bot j := andGate {j}
  na := 0
  lvl g := g.elim0
  isAnd g := g.elim0
  inB g := g.elim0
  inA g := g.elim0
  inA_lt g := g.elim0
  a := Sum.elim (fun _ => ((m / q : ℕ) : ℤ)) (fun g => g.elim0)
  A := {0}

/-- **Proposition 7.3, `q ∣ m`**: the `k` gates `x_i ∧ y_i` (each with multiplicity `m/q`, accepting set
`{0}`) compute `IP_q`. -/
theorem prop73_dvd (m q : ℕ) (hm : 2 ≤ m) (hq : 2 ≤ q) (hqm : q ∣ m) (k : ℕ) :
    ∃ C : ModCirc k 0 m, C.A = {0} ∧ C.na = 0 ∧
      (∃ e : Fin C.nb ≃ Fin k, ∀ j x y, (C.bot j).val x y ↔ x (e j) = 1 ∧ y (e j) = 1) ∧
      (∀ c₀, C.InG c₀) ∧ ∀ x y : BVec k, C.out x y ↔ IPq q x y := by
  refine ⟨dotCirc k m q, rfl, rfl, ⟨Equiv.refl _, fun j x y => ?_⟩, fun c₀ _ => trivial,
    fun x y => ?_⟩
  · exact andGate_singleton_val (n := k) j x y
  · have hL : (dotCirc k m q).Lint x y = ((m / q : ℕ) : ℤ) * (ip x y : ℤ) := by
      unfold ModCirc.Lint
      rw [Fintype.sum_sum_type]
      have h0 : ∀ F : Fin (dotCirc k m q).na → ℤ, ∑ g, F g = 0 :=
        fun F => Finset.sum_eq_zero fun g _ => g.elim0
      rw [h0, add_zero, ip, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have ha : (dotCirc k m q).a (Sum.inl j) = ((m / q : ℕ) : ℤ) := rfl
      have hval : (dotCirc k m q).val x y (Sum.inl j) ↔ x j = 1 ∧ y j = 1 :=
        andGate_singleton_val (n := k) j x y
      have hxy : (((x j : ℕ) * (y j : ℕ) : ℕ) : ℤ) = if x j = 1 ∧ y j = 1 then 1 else 0 := by
        rcases fin2_cases (x j) with hx | hx <;> rcases fin2_cases (y j) with hy | hy <;>
          (rw [hx, hy]; decide)
      rw [ha, hxy]
      by_cases hj : x j = 1 ∧ y j = 1
      · rw [ite_eq_left (hval.mpr hj), ite_eq_left hj]
      · rw [ite_eq_right (fun h => hj (hval.mp h)), ite_eq_right hj]
    unfold ModCirc.out
    rw [ModCirc.out_sum_eq]
    show (((dotCirc k m q).Lint x y : ℤ) : ZMod m) ∈ ({0} : Set (ZMod m)) ↔ IPq q x y
    rw [Set.mem_singleton_iff, ZMod.intCast_zmod_eq_zero_iff_dvd, hL]
    have hmq : (m : ℤ) = ((m / q : ℕ) : ℤ) * (q : ℤ) := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel hqm]
    have hpos : ((m / q : ℕ) : ℤ) ≠ 0 := by
      have : 0 < m / q := Nat.div_pos (Nat.le_of_dvd (by omega) hqm) (by omega)
      exact_mod_cast this.ne'
    rw [hmq, mul_dvd_mul_iff_left hpos, Int.natCast_dvd_natCast]
    exact ⟨Nat.mod_eq_zero_of_dvd, Nat.dvd_of_mod_eq_zero⟩

/-- **Remark 7.4, accepting set `ℤ_m ∖ {0}`**: if `q = p^f` for a prime `p ∣ m`, `IP_q` is computed with
accepting set `ℤ_m ∖ {0}` by at most `(k+1)^{q-1}` AND gates of fan-in at most `2(q-1)`. -/
theorem rem74_compl (m p f : ℕ) (hm : 2 ≤ m) (hp : p.Prime) (hpm : p ∣ m) (k : ℕ) :
    ∃ C : ModCirc k 0 m, C.A = {0}ᶜ ∧ C.IsModAnd (2 * (p ^ f - 1)) ∧
      C.nb ≤ (k + 1) ^ (p ^ f - 1) ∧ (∀ c₀, C.InG c₀) ∧
      ∀ x y : BVec k, C.out x y ↔ IPq (p ^ f) x y := by
  have hpF : Fact p.Prime := ⟨hp⟩
  obtain ⟨c, hc⟩ := lucas_coeffs p f k (p ^ f - 1) le_rfl
  refine ⟨andCirc (smallSets k (p ^ f - 1))
      (fun T => ((m / p : ℕ) : ℤ) * ((if T = ∅ then 1 else 0) - c T)) {0}ᶜ,
    rfl, andCirc_isModAnd _ _ _ (fun T hT => mem_smallSets.mp hT), card_smallSets k _,
    fun c₀ => andCirc_InG _ _ _ c₀, fun x y => ?_⟩
  obtain ⟨z, hzi, hzw⟩ := and_bits x y
  rw [andCirc_out]
  -- the input is `(m/p)(1 - N)`, `N ≡ [p^f ∤ w] (mod p)`
  have h1 : (∑ T ∈ smallSets k (p ^ f - 1),
      (if T = ∅ then (1:ℤ) else 0) * (if ∀ i ∈ T, x i = 1 ∧ y i = 1 then 1 else 0)) = 1 := by
    rw [Finset.sum_eq_single (∅ : Finset (Fin k))]
    · have he : ∀ i ∈ (∅ : Finset (Fin k)), x i = 1 ∧ y i = 1 :=
        fun i hi => absurd hi (Finset.notMem_empty i)
      rw [ite_eq_left (rfl : (∅ : Finset (Fin k)) = ∅), ite_eq_left he, one_mul]
    · intro T _ hT
      rw [ite_eq_right hT, zero_mul]
    · intro h
      exact absurd (mem_smallSets.mpr (by simp)) h
  have h2 : ∀ T ∈ smallSets k (p ^ f - 1), ((m / p : ℕ) : ℤ) * ((if T = ∅ then 1 else 0) - c T) *
      (if ∀ i ∈ T, x i = 1 ∧ y i = 1 then 1 else 0) =
      ((m / p : ℕ) : ℤ) * ((if T = ∅ then (1:ℤ) else 0) *
        (if ∀ i ∈ T, x i = 1 ∧ y i = 1 then 1 else 0) - c T * (if ∀ i ∈ T, z i = 1 then 1 else 0)) := by
    intro T _
    have hiff : (∀ i ∈ T, x i = 1 ∧ y i = 1) ↔ (∀ i ∈ T, z i = 1) :=
      ⟨fun h i hi => (hzi i).mpr (h i hi), fun h i hi => (hzi i).mp (h i hi)⟩
    by_cases hT : ∀ i ∈ T, x i = 1 ∧ y i = 1
    · rw [ite_eq_left hT, ite_eq_left (hiff.mp hT)]
      ring
    · rw [ite_eq_right hT, ite_eq_right (fun h => hT (hiff.mpr h))]
      ring
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, Finset.sum_sub_distrib, h1]
  rw [Set.mem_compl_iff, Set.mem_singleton_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hmp : (m : ℤ) = ((m / p : ℕ) : ℤ) * (p : ℤ) := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel hpm]
  have hpos : ((m / p : ℕ) : ℤ) ≠ 0 := by
    have : 0 < m / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpm) hp.pos
    exact_mod_cast this.ne'
  rw [hmp, mul_dvd_mul_iff_left hpos]
  have hN := hc z
  rw [hzw] at hN
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one, hN]
  by_cases hw : p ^ f ∣ ip x y
  · rw [ite_eq_left hw, sub_zero]
    exact ⟨fun _ => Nat.mod_eq_zero_of_dvd hw, fun _ => one_ne_zero⟩
  · rw [ite_eq_right hw, sub_self]
    exact ⟨fun h => absurd rfl h, fun h => absurd (Nat.dvd_of_mod_eq_zero h) hw⟩

end EpRigidity.R1
