import EpRigidity.MAcc.UpperStatements
import EpRigidity.Proofs.M.Covering

/-!
# Upper bounds: Remark 3.4(a), (c) and Proposition 7.3 (arXiv:2612.00720v7; not in v6)

For a prime `p` and `f ≥ 1`, `poly_rep` writes `[p^f ∤ ⟨x, y⟩]` as an `𝔽_p`-combination of the
`AND` gates `⋀_{i ∈ T} (x_i ∧ y_i)` with `|T| ≤ D` for any `D ≥ p^f - 1`. It does so by applying the
digit polynomial of Lemma 3.8 (`ThmM.pp_poly`) to `z_i = x_i ∧ y_i`, since `⟨x, y⟩ = ∑ z_i`. Lift the
coefficients to integers, and let `T̃_p` be the resulting integer combination of gates. Then:

* (a) `L = ∑_{p ∣ q} (m/p) T̃_p` satisfies `m ∣ L` iff `p ∣ T̃_p` for every `p ∣ q`, that is, iff
  `p^{v_p(q)} ∣ ⟨x, y⟩` for every `p ∣ q`, that is, iff `q ∣ ⟨x, y⟩`. This uses that every prime
  factor of `q` divides `m`: the term `(m/p) T̃_p` is divisible by `r^{v_r(m)}` for every prime
  `r ≠ p`, and `r^{v_r(m)} ∣ (m/r) X` iff `r ∣ X`.
* (c) For `q = p^f` with `p ∣ m`: `L = (m/p)(1 - T̃_p)` satisfies `m ∣ L` iff `T̃_p ≡ 1 (mod p)`, that
  is, iff `q ∤ ⟨x, y⟩`.

The constant `1` is the gate with `T = ∅`. The gates are indexed by the sets `T` with `|T| ≤ D`, at
most `(k+1)^D` of them (`card_small_subsets`).
-/

open Finset

namespace EpRigidity

namespace MAcc

open Classical

/-! ## Generalities -/

theorem modTop_iff_int {m s : ℕ} (A : Set (ZMod m)) (a : Fin s → ℤ) (g : Fin s → Prop) :
    modTop m A a g ↔ (((∑ j, a j * (if g j then (1 : ℤ) else 0) : ℤ)) : ZMod m) ∈ A := by
  have h : (((∑ j, a j * (if g j then (1 : ℤ) else 0) : ℤ)) : ZMod m) =
      ∑ j, (a j : ZMod m) * (if g j then (1 : ZMod m) else 0) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Int.cast_mul]
    split_ifs <;> simp
  unfold modTop
  rw [h]

theorem modTop_zero_iff {m s : ℕ} (a : Fin s → ℤ) (g : Fin s → Prop) :
    modTop m {0} a g ↔ (m : ℤ) ∣ ∑ j, a j * (if g j then (1 : ℤ) else 0) := by
  rw [modTop_iff_int, Set.mem_singleton_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem IPq_iff_dvd (q : ℕ) {k : ℕ} (x y : BVec k) : IPq q x y ↔ (q : ℤ) ∣ (ip x y : ℤ) := by
  unfold IPq
  rw [Int.natCast_dvd_natCast, Nat.dvd_iff_mod_eq_zero]

/-- Reindexing a sum over `Fin #S` as a sum over `S`. -/
theorem sum_equivFin {α β : Type*} [AddCommMonoid β] (S : Finset α) (F : α → β) :
    ∑ j : Fin S.card, F (S.equivFin.symm j) = ∑ T ∈ S, F T := by
  rw [Equiv.sum_comp S.equivFin.symm (fun t : S => F t), Finset.sum_coe_sort S F]

/-! ## `AND` gates as `SYM_1` gates -/

/-- `⋀_{i ∈ T} (x_i ∧ y_i)` as the `SYM_1` gate `[∑_{i ∈ T} (x_i + y_i) = 2|T|]`. -/
def andSym {k : ℕ} (T : Finset (Fin k)) : SymGate k 1 where
  u := fun i => if i ∈ T then 1 else 0
  v := fun i => if i ∈ T then 1 else 0
  G := fun n => decide (n = 2 * (T.card : ℤ))
  hu := fun i => by split_ifs <;> simp
  hv := fun i => by split_ifs <;> simp

theorem fin2_add_eq_two (a b : Fin 2) :
    ((a : ℕ) : ℤ) + ((b : ℕ) : ℤ) = 2 ↔ a = 1 ∧ b = 1 := by
  fin_cases a <;> fin_cases b <;> decide

theorem fin2_add_le_two (a b : Fin 2) : ((a : ℕ) : ℤ) + ((b : ℕ) : ℤ) ≤ 2 := by
  fin_cases a <;> fin_cases b <;> decide

theorem andSym_fires {k : ℕ} (T : Finset (Fin k)) (x y : BVec k) :
    (andSym T).fires x y ↔ andGate T x y := by
  have hlin : linZ (andSym T).u (andSym T).v x y =
      ∑ i ∈ T, (((x i : ℕ) : ℤ) + ((y i : ℕ) : ℤ)) := by
    simp only [linZ, andSym, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_add_distrib]
  have h2 : (2 * (T.card : ℤ)) = ∑ _i ∈ T, (2 : ℤ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hle : ∀ i ∈ T, ((x i : ℕ) : ℤ) + ((y i : ℕ) : ℤ) ≤ 2 := fun i _ => fin2_add_le_two _ _
  unfold SymGate.fires
  rw [hlin]
  simp only [andSym, decide_eq_true_eq]
  rw [h2, Finset.sum_eq_sum_iff_of_le hle]
  unfold andGate
  exact forall₂_congr fun i _ => fin2_add_eq_two (x i) (y i)

/-! ## The polynomial of `[p^f ∤ ⟨x, y⟩]` in the `AND` gates -/

/-- The subsets of `Fin k` with at most `D` elements. -/
def smallSets (k D : ℕ) : Finset (Finset (Fin k)) := univ.filter fun T => T.card ≤ D

theorem mem_smallSets {k D : ℕ} {T : Finset (Fin k)} : T ∈ smallSets k D ↔ T.card ≤ D := by
  simp [smallSets]

theorem card_smallSets (k D : ℕ) : (smallSets k D).card ≤ (k + 1) ^ D := card_small_subsets k D

theorem mlMono_support_eq {s : ℕ} (μ : Fin s →₀ ℕ) (hμ : ∀ j, μ j ≤ 1) :
    mlMono μ.support = μ := by
  ext j
  rw [mlMono_apply]
  split_ifs with h
  · have h1 := Finsupp.mem_support_iff.mp h
    have h2 := hμ j
    omega
  · exact (Finsupp.notMem_support_iff.mp h).symm

theorem fin2_and_val (a b : Fin 2) :
    (((if a = 1 ∧ b = 1 then 1 else 0 : Fin 2) : ℕ) : ℤ) = ((a : ℕ) : ℤ) * ((b : ℕ) : ℤ) := by
  fin_cases a <;> fin_cases b <;> decide

theorem fin2_and_one (a b : Fin 2) :
    (if a = 1 ∧ b = 1 then 1 else 0 : Fin 2) = 1 ↔ (a = 1 ∧ b = 1) := by
  fin_cases a <;> fin_cases b <;> decide

/-- `[p^f ∤ ⟨x, y⟩]` as an `𝔽_p`-combination of the `AND` gates with `|T| ≤ D`. -/
theorem poly_rep (p f k D : ℕ) [Fact p.Prime] (hD : p ^ f - 1 ≤ D) :
    ∃ c : Finset (Fin k) → ZMod p, ∀ x y : BVec k,
      (∑ T ∈ smallSets k D, c T * (if andGate T x y then (1 : ZMod p) else 0)) =
        if ((p ^ f : ℕ) : ℤ) ∣ (ip x y : ℤ) then 0 else 1 := by
  obtain ⟨P, hPd, hml, -, hev⟩ := ThmM.pp_poly (p := p) (s := k) f (fun _ => (1 : ℤ))
  refine ⟨fun T => P.coeff (mlMono T), fun x y => ?_⟩
  beta_reduce
  let z : Fin k → Fin 2 := fun i => if x i = 1 ∧ y i = 1 then 1 else 0
  have hsum : (∑ j, (1 : ℤ) * ((z j : ℕ) : ℤ)) = (ip x y : ℤ) := by
    unfold ip
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_mul, Nat.cast_mul]
    exact fin2_and_val (x j) (y j)
  have hev' := hev z
  simp only [hsum] at hev'
  rw [← hev', show ThmM.pt01 z = (fun j => ((z j : ℕ) : ZMod p)) from rfl,
    ThmM.eval_multilinear P hml z]
  have hgate : ∀ T : Finset (Fin k), (∀ i ∈ T, z i = 1) ↔ andGate T x y := fun T =>
    forall₂_congr fun i _ => fin2_and_one (x i) (y i)
  have hsmall : ∀ μ ∈ P.support, μ.support ∈ smallSets k D := by
    intro μ hμ
    rw [mem_smallSets]
    calc μ.support.card = ∑ j ∈ μ.support, 1 := by simp
      _ ≤ ∑ j ∈ μ.support, μ j := Finset.sum_le_sum fun j hj =>
          Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
      _ = μ.sum (fun _ e => e) := rfl
      _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hμ
      _ ≤ D := hPd.trans hD
  have hinj : Set.InjOn Finsupp.support (P.support : Set (Fin k →₀ ℕ)) := by
    intro μ₁ h₁ μ₂ h₂ he
    rw [← mlMono_support_eq μ₁ (hml μ₁ h₁), ← mlMono_support_eq μ₂ (hml μ₂ h₂), he]
  have hsub : P.support.image Finsupp.support ⊆ smallSets k D := by
    intro T hT
    obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.mp hT
    exact hsmall μ hμ
  have hzero : ∀ T ∈ smallSets k D, T ∉ P.support.image Finsupp.support →
      P.coeff (mlMono T) * (if andGate T x y then (1 : ZMod p) else 0) = 0 := by
    intro T _ hT'
    have hn : mlMono T ∉ P.support := fun h =>
      hT' (Finset.mem_image.mpr ⟨mlMono T, h, mlMono_support T⟩)
    rw [MvPolynomial.notMem_support_iff.mp hn, zero_mul]
  rw [← Finset.sum_subset hsub hzero, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [mlMono_support_eq μ (hml μ hμ)]
  by_cases hg : andGate μ.support x y
  · rw [ite_eq_left hg, ite_eq_left ((hgate μ.support).mpr hg)]
  · rw [ite_eq_right hg, ite_eq_right (fun h => hg ((hgate μ.support).mp h))]

/-! ## Divisibility -/

theorem dvd_div_mul_iff {m p : ℕ} (hpm : p ∣ m) (hmp : 0 < m / p) (X : ℤ) :
    (m : ℤ) ∣ ((m / p : ℕ) : ℤ) * X ↔ (p : ℤ) ∣ X := by
  have hm : (m : ℤ) = (p : ℤ) * ((m / p : ℕ) : ℤ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hpm]
  rw [hm, mul_comm ((m / p : ℕ) : ℤ) X]
  exact mul_dvd_mul_iff_right (by exact_mod_cast hmp.ne')

theorem ordProj_dvd_div {m p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpm : p ∣ m) (hne : p ≠ r) :
    r ^ m.factorization r ∣ m / p := by
  have h1 : r ^ m.factorization r ∣ p * (m / p) := by
    rw [Nat.mul_div_cancel' hpm]
    exact Nat.ordProj_dvd m r
  have hcop : Nat.Coprime (r ^ m.factorization r) p :=
    Nat.Coprime.pow_left _ ((Nat.coprime_primes hr hp).mpr hne.symm)
  exact hcop.dvd_of_dvd_mul_left h1

theorem ordProj_dvd_div_self_mul_iff {m r : ℕ} (hr : r.Prime) (hrm : r ∣ m) (hm : m ≠ 0)
    (X : ℤ) : ((r ^ m.factorization r : ℕ) : ℤ) ∣ ((m / r : ℕ) : ℤ) * X ↔ (r : ℤ) ∣ X := by
  have he1 : 1 ≤ m.factorization r := (hr.dvd_iff_one_le_factorization hm).mp hrm
  have hmu : r ^ m.factorization r * (m / r ^ m.factorization r) = m :=
    Nat.ordProj_mul_ordCompl_eq_self m r
  have hru : ¬ r ∣ m / r ^ m.factorization r := Nat.not_dvd_ordCompl hr hm
  obtain ⟨e, he⟩ : ∃ e, m.factorization r = e + 1 := ⟨m.factorization r - 1, by omega⟩
  rw [he] at hmu hru ⊢
  generalize m / r ^ (e + 1) = u at hmu hru
  subst hmu
  have hdiv : r ^ (e + 1) * u / r = r ^ e * u := by
    rw [pow_succ, mul_comm (r ^ e) r, mul_assoc, Nat.mul_div_cancel_left _ hr.pos]
  rw [hdiv]
  push_cast
  rw [pow_succ, mul_assoc, mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hr.ne_zero))]
  have hp : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
  constructor
  · intro h
    rcases hp.dvd_or_dvd h with h1 | h1
    · exact absurd (Int.natCast_dvd_natCast.mp h1) hru
    · exact h1
  · intro h
    exact dvd_mul_of_dvd_right h _

/-! ## Remark 3.4(c): `¬ IP_{p^f}` with accepting set `{0}` when `p ∣ m` -/

theorem M_rem_upper_negIP_holds : M_rem_upper_negIP := by
  intro p f m k hp hf hm hpm
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨c, hc⟩ := poly_rep p f k (p ^ f - 1) le_rfl
  set S := smallSets k (p ^ f - 1) with hS
  let coef : Finset (Fin k) → ℤ := fun T =>
    ((m / p : ℕ) : ℤ) * ((if T = ∅ then 1 else 0) - ((c T).val : ℤ))
  have hmp : 0 < m / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpm) hp.pos
  have hempty : (∅ : Finset (Fin k)) ∈ S := by rw [hS, mem_smallSets]; simp
  have hcircuit : ∀ x y : BVec k,
      (m : ℤ) ∣ ∑ T ∈ S, coef T * (if andGate T x y then (1 : ℤ) else 0) ↔
        ¬ IPq (p ^ f) x y := by
    intro x y
    have hsplit : ∑ T ∈ S, coef T * (if andGate T x y then (1 : ℤ) else 0) =
        ((m / p : ℕ) : ℤ) * (1 - ∑ T ∈ S, ((c T).val : ℤ) *
          (if andGate T x y then (1 : ℤ) else 0)) := by
      have h1 : ∑ T ∈ S, (if T = ∅ then (1 : ℤ) else 0) * (if andGate T x y then (1 : ℤ) else 0)
          = 1 := by
        have hg0 : andGate (∅ : Finset (Fin k)) x y := fun i hi => absurd hi (Finset.notMem_empty i)
        rw [Finset.sum_eq_single_of_mem (∅ : Finset (Fin k)) hempty]
        · rw [ite_eq_left rfl, one_mul, ite_eq_left hg0]
        · intro T _ hT
          rw [ite_eq_right hT, zero_mul]
      simp only [coef, mul_assoc, ← Finset.mul_sum]
      congr 1
      simp only [sub_mul, Finset.sum_sub_distrib, h1]
    have hcast : ((∑ T ∈ S, ((c T).val : ℤ) * (if andGate T x y then (1 : ℤ) else 0) : ℤ) :
        ZMod p) = ∑ T ∈ S, c T * (if andGate T x y then (1 : ZMod p) else 0) := by
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      split_ifs <;> simp
    rw [hsplit, dvd_div_mul_iff hpm hmp, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub,
      Int.cast_one, hcast, hc x y, IPq_iff_dvd]
    by_cases hd : ((p ^ f : ℕ) : ℤ) ∣ (ip x y : ℤ)
    · rw [ite_eq_left hd, sub_zero]
      exact ⟨fun h => absurd h one_ne_zero, fun h => absurd hd h⟩
    · rw [ite_eq_right hd, sub_self]
      exact ⟨fun _ => hd, fun _ => rfl⟩
  have hfan : ∀ T ∈ S, 2 * T.card ≤ 2 * (p ^ f - 1) := fun T hT => by
    have := mem_smallSets.mp hT
    omega
  refine ⟨S.card, card_smallSets k _, ⟨fun j => coef (S.equivFin.symm j),
    fun j => (S.equivFin.symm j : Finset (Fin k)), fun j => hfan _ (S.equivFin.symm j).2,
    fun x y => ?_⟩, ⟨fun j => coef (S.equivFin.symm j),
    fun j => andSym (S.equivFin.symm j : Finset (Fin k)), Or.inl fun x y => ?_⟩⟩
  · rw [modTop_zero_iff,
      sum_equivFin S (fun T => coef T * (if andGate T x y then (1 : ℤ) else 0))]
    exact hcircuit x y
  · simp only [andSym_fires]
    rw [modTop_zero_iff,
      sum_equivFin S (fun T => coef T * (if andGate T x y then (1 : ℤ) else 0))]
    exact hcircuit x y

/-! ## Remark 3.4(a): `IP_q` with accepting set `{0}` when every prime factor of `q` divides `m` -/

theorem M_rem_upper_IP_holds : M_rem_upper_IP := by
  intro q m k hq hm hqm
  have hrep : ∀ p ∈ q.primeFactors, ∃ c : Finset (Fin k) → ZMod p, ∀ x y : BVec k,
      (∑ T ∈ smallSets k (Dm q), c T * (if andGate T x y then (1 : ZMod p) else 0)) =
        if ((p ^ q.factorization p : ℕ) : ℤ) ∣ (ip x y : ℤ) then 0 else 1 := by
    intro p hp
    have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    exact poly_rep p (q.factorization p) k (Dm q) (ThmM.primePow_le_Dm q p hp)
  choose! c hc using hrep
  set S := smallSets k (Dm q) with hS
  let Tt : ℕ → BVec k → BVec k → ℤ := fun p x y =>
    ∑ T ∈ S, ((c p T).val : ℤ) * (if andGate T x y then (1 : ℤ) else 0)
  let coef : Finset (Fin k) → ℤ := fun T =>
    ∑ p ∈ q.primeFactors, ((m / p : ℕ) : ℤ) * ((c p T).val : ℤ)
  have hL : ∀ x y, ∑ T ∈ S, coef T * (if andGate T x y then (1 : ℤ) else 0) =
      ∑ p ∈ q.primeFactors, ((m / p : ℕ) : ℤ) * Tt p x y := by
    intro x y
    simp only [coef, Tt, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have hTt : ∀ r ∈ q.primeFactors, ∀ x y, (r : ℤ) ∣ Tt r x y ↔
      ((r ^ q.factorization r : ℕ) : ℤ) ∣ (ip x y : ℤ) := by
    intro r hr x y
    have : Fact r.Prime := ⟨Nat.prime_of_mem_primeFactors hr⟩
    have : NeZero r := ⟨(Nat.prime_of_mem_primeFactors hr).ne_zero⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hcast : ((Tt r x y : ℤ) : ZMod r) =
        ∑ T ∈ S, c r T * (if andGate T x y then (1 : ZMod r) else 0) := by
      simp only [Tt]
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      split_ifs <;> simp
    rw [hcast, hc r hr x y]
    by_cases hd : ((r ^ q.factorization r : ℕ) : ℤ) ∣ (ip x y : ℤ)
    · rw [ite_eq_left hd]
      exact ⟨fun _ => hd, fun _ => rfl⟩
    · rw [ite_eq_right hd]
      exact ⟨fun h => absurd h one_ne_zero, fun h => absurd h hd⟩
  have hcomp : ∀ r ∈ q.primeFactors, ∀ x y,
      ((r ^ m.factorization r : ℕ) : ℤ) ∣ ∑ p ∈ q.primeFactors, ((m / p : ℕ) : ℤ) * Tt p x y ↔
        (r : ℤ) ∣ Tt r x y := by
    intro r hr x y
    have hrp := Nat.prime_of_mem_primeFactors hr
    rw [← Finset.add_sum_erase _ _ hr]
    have hrest : ((r ^ m.factorization r : ℕ) : ℤ) ∣
        ∑ p ∈ q.primeFactors.erase r, ((m / p : ℕ) : ℤ) * Tt p x y := by
      refine Finset.dvd_sum fun p hp => ?_
      have hpr : p ≠ r := Finset.ne_of_mem_erase hp
      have hpq := Finset.mem_of_mem_erase hp
      exact Dvd.dvd.mul_right (Int.natCast_dvd_natCast.mpr
        (ordProj_dvd_div (Nat.prime_of_mem_primeFactors hpq) hrp (hqm p hpq) hpr)) _
    rw [dvd_add_left hrest]
    exact ordProj_dvd_div_self_mul_iff hrp (hqm r hr) (by omega) _
  have hnot : ∀ r, r ∉ q.primeFactors → r ∈ m.primeFactors → ∀ x y,
      ((r ^ m.factorization r : ℕ) : ℤ) ∣ ∑ p ∈ q.primeFactors, ((m / p : ℕ) : ℤ) * Tt p x y := by
    intro r hr hrm x y
    refine Finset.dvd_sum fun p hp => ?_
    have hpr : p ≠ r := fun h => hr (h ▸ hp)
    exact Dvd.dvd.mul_right (Int.natCast_dvd_natCast.mpr
      (ordProj_dvd_div (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hrm)
        (hqm p hp) hpr)) _
  have hmain : ∀ x y : BVec k,
      (m : ℤ) ∣ ∑ T ∈ S, coef T * (if andGate T x y then (1 : ℤ) else 0) ↔ IPq q x y := by
    intro x y
    rw [hL, ThmM.int_dvd_iff_primePow m (by omega), IPq_iff_dvd,
      ThmM.int_dvd_iff_primePow q (by omega)]
    constructor
    · intro h r hr
      have hrm : r ∈ m.primeFactors := Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hr, hqm r hr, by omega⟩
      exact (hTt r hr x y).mp ((hcomp r hr x y).mp (h r hrm))
    · intro h r hrm
      by_cases hr : r ∈ q.primeFactors
      · exact (hcomp r hr x y).mpr ((hTt r hr x y).mpr (h r hr))
      · exact hnot r hr hrm x y
  have hfan : ∀ T ∈ S, 2 * T.card ≤ 2 * Dm q := fun T hT => by
    have := mem_smallSets.mp hT
    omega
  refine ⟨S.card, card_smallSets k _, ⟨fun j => coef (S.equivFin.symm j),
    fun j => (S.equivFin.symm j : Finset (Fin k)), fun j => hfan _ (S.equivFin.symm j).2,
    fun x y => ?_⟩, ⟨fun j => coef (S.equivFin.symm j), {0},
    fun j => andSym (S.equivFin.symm j : Finset (Fin k)), Or.inl rfl, Or.inl fun x y => ?_⟩⟩
  · rw [modTop_zero_iff,
      sum_equivFin S (fun T => coef T * (if andGate T x y then (1 : ℤ) else 0))]
    exact hmain x y
  · simp only [andSym_fires]
    rw [modTop_zero_iff,
      sum_equivFin S (fun T => coef T * (if andGate T x y then (1 : ℤ) else 0))]
    exact hmain x y

/-! ## Proposition 7.3 -/

theorem Dm_le_pred {q : ℕ} (hq : q ≠ 0) : Dm q ≤ q - 1 := by
  unfold Dm
  exact Finset.sup_le fun p _ => Nat.sub_le_sub_right (Nat.ordProj_le p hq) 1

theorem ModAndComputesIPq_mono {q m d d' k s : ℕ} {A : Set (ZMod m)} (h : d ≤ d')
    (hc : ModAndComputesIPq q m d k s A) : ModAndComputesIPq q m d' k s A := by
  obtain ⟨a, T, hT, hf⟩ := hc
  exact ⟨a, T, fun j => (hT j).trans h, hf⟩

theorem modm_prop_upper_holds : modm_prop_upper := by
  intro q m k hq hm hqm
  refine ⟨?_, fun hqm' => ?_⟩
  · obtain ⟨s, hs, hc, -⟩ := M_rem_upper_IP_holds q m k hq hm hqm
    have hD := Dm_le_pred (show q ≠ 0 by omega)
    refine ⟨s, ?_, ModAndComputesIPq_mono (by omega) hc⟩
    exact hs.trans ((Nat.pow_le_pow_right (by omega) hD).trans (Nat.le_succ _))
  · -- `q ∣ m`: the `k` gates `x_i ∧ y_i`, each with multiplicity `m/q`
    have hmq : 0 < m / q := Nat.div_pos (Nat.le_of_dvd (by omega) hqm') (by omega)
    refine ⟨fun _ => ((m / q : ℕ) : ℤ), fun j => {j}, fun j => by simp, fun x y => ?_⟩
    rw [modTop_zero_iff, IPq_iff_dvd]
    have hsum : ∑ j : Fin k, ((m / q : ℕ) : ℤ) * (if andGate {j} x y then (1 : ℤ) else 0) =
        ((m / q : ℕ) : ℤ) * (ip x y : ℤ) := by
      rw [← Finset.mul_sum]
      congr 1
      unfold ip
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hg : andGate {j} x y ↔ x j = 1 ∧ y j = 1 := by
        unfold andGate
        simp
      rw [Nat.cast_mul, ← fin2_and_val (x j) (y j)]
      by_cases h : x j = 1 ∧ y j = 1
      · rw [ite_eq_left (hg.mpr h), ite_eq_left h]
        rfl
      · rw [ite_eq_right (fun h' => h (hg.mp h')), ite_eq_right h]
        rfl
    rw [hsum]
    exact dvd_div_mul_iff hqm' hmq _

end MAcc

end EpRigidity
