import EpRigidity.MAcc.Mod2pAlg
import EpRigidity.MAcc.RepMo
import EpRigidity.Proofs.V4.MoFinal

/-!
# Remark 3.4: `MOD_{2p} ∘ MOD_2` circuits with any accepting set

Remark 3.4 of the paper: for every odd prime `p` and `gcd(q, 2p) = 1`, every `MOD_{2p} ∘ MOD_2` circuit computing
`MOD_q`, with any accepting set, has `2^{Ω(n)}` gates, "since `S(x) mod 2` is a single parity and so the circuit is a
`MOD_p ∘ MOD_2` circuit with `O_p(s^{p−1})` gates".

* `Mo_rem_2p` — the statement, for `MOD_q^R` with `∅ ≠ R ⊊ ℤ_q`: there are `ε > 0` and `n₀` with
  `s + 1 ≥ exp(εn)` for `n ≥ n₀`; `Mo_rem_2p_holds` proves it from Theorem 3.40 (`Mo_thm_holds`, `m = p`, `m' = 2`).
* The reduction: the sum `S(x)` of the top gate, read modulo `2`, is one parity `β₀ + ⟨w', x⟩ mod 2` (`sum_mod2`);
  by the Chinese remainder theorem the top gate accepts iff `(S mod 2, S mod p)` lies in the image `A'` of the
  accepting set; and by Fermat's little theorem this happens iff
  `F(x) = ∑_{(β, ρ) ∈ A'} [S mod 2 = β] (1 − (S mod p − ρ)^{p−1}) ≠ 0` in `ℤ_p` (inside `Mo_rem_2p_holds`). `F` is
  a combination of at most `4p (s + 1)^{p−1}` odd-parity gates (`Mod2pAlg.lean`), hence a `MOD_p ∘ MOD_2` circuit
  with accepting set `ℤ_p ∖ {0}`.
-/

namespace EpRigidity

open Classical Finset

/-- **Remark 3.4, `MOD_{2p} ∘ MOD_2` circuits with any accepting set.** For every odd prime `p` and every `q ≥ 2` with
`gcd(q, 2p) = 1` there are `ε > 0` and `n₀` such that, for `n ≥ n₀`, every `MOD_{2p} ∘ MOD_2` circuit of size `s`, with
any accepting set `A ⊆ ℤ_{2p}`, that computes `MOD_q^R` on `{0,1}ⁿ` with `∅ ≠ R ⊊ ℤ_q` satisfies `s + 1 ≥ exp(εn)`. -/
def Mo_rem_2p : Prop :=
  ∀ p q : ℕ, p.Prime → p ≠ 2 → 2 ≤ q → Nat.Coprime q (2 * p) →
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ (n s : ℕ) (R : Set (ZMod q)) (A : Set (ZMod (2 * p))), n₀ ≤ n →
      R.Nonempty → R ≠ Set.univ → ModModComputesModqRAcc q (2 * p) 2 n s R A →
        Real.exp (ε * n) ≤ (s : ℝ) + 1

namespace Mod2p

/-- `[y ∈ B]` for `y ∈ ℤ_2`, as an affine function of `[y = 1]`. -/
theorem mem_indicator {R : Type*} [CommRing R] (B : Set (ZMod 2)) (y : ZMod 2) :
    (if y ∈ B then (1 : R) else 0) = (if (0 : ZMod 2) ∈ B then 1 else 0) +
      ((if (1 : ZMod 2) ∈ B then 1 else 0) - (if (0 : ZMod 2) ∈ B then 1 else 0)) * (if y = 1 then 1 else 0) := by
  have hz : ∀ b : ZMod 2, b ≠ 1 → b = 0 := by decide
  by_cases hy : y = 1
  · rw [hy, ite_eq_left rfl]
    ring
  · rw [hz y hy, ite_eq_right (show ¬ ((0 : ZMod 2) = 1) by decide)]
    ring

/-- A `MOD_2` gate, as a value in `ℤ_p`, is a combination of one odd-parity gate. -/
theorem gate_comb (p : ℕ) {n : ℕ} (w : Fin n → ℤ) (B : Set (ZMod 2)) :
    Comb p n 1 (fun x => if modGate1 2 w B x then 1 else 0) :=
  (((Comb.gate w).smul ((if (1 : ZMod 2) ∈ B then 1 else 0) - (if (0 : ZMod 2) ∈ B then 1 else 0))).add
      (Comb.const (if (0 : ZMod 2) ∈ B then 1 else 0))).congr_fun fun x => by
    rw [show (if modGate1 2 w B x then (1 : ZMod p) else 0) = if par w x ∈ B then 1 else 0 from rfl,
      mem_indicator B (par w x)]
    unfold oddG
    ring

/-- Finite sums of combinations. -/
theorem Comb.finsum {p n M : ℕ} {α : Type*} (t : Finset α) (f : α → BVec n → ZMod p)
    (h : ∀ j ∈ t, Comb p n M (f j)) : Comb p n (t.card * M) (fun x => ∑ j ∈ t, f j x) := by
  induction t using Finset.induction_on with
  | empty => exact ((Comb.const 0).mono (Nat.zero_le _)).congr_fun fun x => Finset.sum_empty.symm
  | insert a t ha ih =>
    have h1 := h a (Finset.mem_insert_self a t)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ((h1.add h2).mono ?_).congr_fun fun x => ?_
    · rw [Finset.card_insert_of_notMem ha]
      ring_nf
      omega
    · rw [Finset.sum_insert ha]

/-- **A combination is a `MOD_p ∘ MOD_2` circuit**: if `f` is a combination of at most `N` odd-parity gates, there is
a `MOD_p ∘ MOD_2` circuit of size `s' ≤ N + 1` with accepting set `ℤ_p ∖ {0}` that fires exactly where `f(x) ≠ 0`. -/
theorem Comb.circuit {p n N : ℕ} [NeZero p] {f : BVec n → ZMod p} (hf : Comb p n N f) :
    ∃ s' ≤ N + 1, ∃ (a : Fin s' → ℤ) (w : Fin s' → Fin n → ℤ) (B : Fin s' → Set (ZMod 2)),
      ∀ x, modTop p {0}ᶜ a (fun j => modGate1 2 (w j) (B j) x) ↔ f x ≠ 0 := by
  obtain ⟨ι, hι, c₀, c, u, hc, hf⟩ := hf
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι + 1, by omega,
    Fin.lastCases ((c₀.val : ℕ) : ℤ) (fun i => (((c (e.symm i)).val : ℕ) : ℤ)),
    Fin.lastCases (fun _ => 0) (fun i => u (e.symm i)),
    Fin.lastCases Set.univ (fun _ => {1}), fun x => ?_⟩
  unfold modTop
  rw [Set.mem_compl_iff, Set.mem_singleton_iff, hf x, Fin.sum_univ_castSucc]
  simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
  have hlast : modGate1 2 (fun _ : Fin n => (0 : ℤ)) Set.univ x := Set.mem_univ _
  have hg : ∀ v : Fin n → ℤ, (if modGate1 2 v {1} x then (1 : ZMod p) else 0) = oddG p v x := fun v => by
    unfold oddG
    by_cases h : par v x = 1
    · rw [ite_eq_left (show modGate1 2 v {1} x from h), ite_eq_left h]
    · rw [ite_eq_right (show ¬ modGate1 2 v {1} x from h), ite_eq_right h]
  have hgate : ∀ i : Fin (Fintype.card ι),
      (((((c (e.symm i)).val : ℕ) : ℤ) : ZMod p) * if modGate1 2 (u (e.symm i)) {1} x then 1 else 0) =
        c (e.symm i) * oddG p (u (e.symm i)) x := fun i => by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, hg]
  rw [ite_eq_left hlast, Int.cast_natCast, ZMod.natCast_zmod_val, mul_one, Finset.sum_congr rfl fun i _ => hgate i,
    Equiv.sum_comp e.symm (fun k => c k * oddG p (u k) x), add_comm]

/-- The value of a `MOD_2` gate in `ℤ_2` is an affine function of the parity. -/
theorem gate_mod2 {n : ℕ} (w : Fin n → ℤ) (B : Set (ZMod 2)) (x : BVec n) :
    (if modGate1 2 w B x then (1 : ZMod 2) else 0) = (if (0 : ZMod 2) ∈ B then 1 else 0) +
      ((if (1 : ZMod 2) ∈ B then 1 else 0) - (if (0 : ZMod 2) ∈ B then 1 else 0)) * par w x := by
  have hy : ∀ y : ZMod 2, (if y = 1 then (1 : ZMod 2) else 0) = y := by decide
  rw [show (if modGate1 2 w B x then (1 : ZMod 2) else 0) = if par w x ∈ B then 1 else 0 from rfl,
    mem_indicator B (par w x), hy]

theorem par_zsmul {n : ℕ} (k : ℤ) (u : Fin n → ℤ) (x : BVec n) : par (k • u) x = (k : ZMod 2) * par u x := by
  unfold par
  push_cast
  rw [Finset.mul_sum]
  congr 1
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

theorem par_finsum {n : ℕ} {α : Type*} (t : Finset α) (u : α → Fin n → ℤ) (x : BVec n) :
    par (∑ j ∈ t, u j) x = ∑ j ∈ t, par (u j) x := by
  induction t using Finset.induction_on with
  | empty => simp [par]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, par_add, ih]

/-- **The sum of a layer of `MOD_2` gates, modulo 2, is one parity** `β₀ + ⟨w', x⟩ mod 2`. -/
theorem sum_mod2 {n s : ℕ} (a : Fin s → ℤ) (w : Fin s → Fin n → ℤ) (B : Fin s → Set (ZMod 2)) :
    ∃ (β₀ : ZMod 2) (w' : Fin n → ℤ), ∀ x,
      (∑ j, (a j : ZMod 2) * (if modGate1 2 (w j) (B j) x then 1 else 0)) = β₀ + par w' x := by
  refine ⟨∑ j, (a j : ZMod 2) * (if (0 : ZMod 2) ∈ B j then 1 else 0),
    ∑ j, ((((a j : ZMod 2) * ((if (1 : ZMod 2) ∈ B j then 1 else 0) -
      (if (0 : ZMod 2) ∈ B j then 1 else 0))).val : ℕ) : ℤ) • w j, fun x => ?_⟩
  rw [par_finsum]
  simp only [par_zsmul, gate_mod2, Int.cast_natCast, ZMod.natCast_zmod_val, mul_add, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-- A ring hom maps the sum of a top gate to the corresponding sum. -/
theorem hom_topSum {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {s : ℕ} (a : Fin s → ℤ)
    (g : Fin s → Prop) :
    f (∑ j, (a j : R) * (if g j then 1 else 0)) = ∑ j, (a j : S) * (if g j then 1 else 0) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_intCast]
  split_ifs <;> simp

/-- Fermat's little theorem as an indicator: `1 − y^{p−1} = [y = 0]` in `ℤ_p`. -/
theorem fermat_ind {p : ℕ} [Fact p.Prime] (y : ZMod p) : 1 - y ^ (p - 1) = if y = 0 then 1 else 0 := by
  by_cases hy : y = 0
  · have hp := (Fact.out : p.Prime).two_le
    rw [hy, ite_eq_left rfl, zero_pow (by omega)]
    ring
  · rw [ite_eq_right hy, ZMod.pow_card_sub_one_eq_one hy]
    ring

/-- The indicator `[β₀ + ⟨w', x⟩ = β]` in `ℤ_p` is a combination of one odd-parity gate. -/
theorem ind_comb (p : ℕ) {n : ℕ} (β₀ β : ZMod 2) (w' : Fin n → ℤ) :
    Comb p n 1 (fun x => if β₀ + par w' x = β then 1 else 0) := by
  have hz : ∀ b : ZMod 2, b ≠ 1 → b = 0 := by decide
  by_cases h : β - β₀ = 1
  · have hβ : β = β₀ + 1 := by rw [← h]; ring
    refine (Comb.gate w').congr_fun fun x => ?_
    unfold oddG
    simp only [hβ, add_right_inj]
  · have hβ : β = β₀ := by
      have := hz _ h
      rw [sub_eq_zero] at this
      exact this
    refine ((Comb.gate w').const_sub 1).congr_fun fun x => ?_
    unfold oddG
    rw [hβ]
    by_cases hy : par w' x = 1
    · rw [ite_eq_left hy, ite_eq_right (by rw [hy]; simp)]
      ring
    · rw [ite_eq_right hy, ite_eq_left (by rw [hz _ hy]; simp)]
      ring

end Mod2p

open Mod2p in
/-- **Remark 3.4, `MOD_{2p} ∘ MOD_2` circuits with any accepting set**, from Theorem 3.40 (`Mo_thm_holds` with
`m = p`, `m' = 2`): with `ε = ε_{3.40}/(2 D(p) (p − 1))`, where `ε_{3.40} = epsMo 2 q (2^{D(p)})` is the constant of
Theorem 3.40 and `D(p) = p − 1`. -/
theorem Mo_rem_2p_holds : Mo_rem_2p := by
  intro p q hp hp2 hq hcop
  have hfact : Fact p.Prime := ⟨hp⟩
  have hne : NeZero p := ⟨hp.ne_zero⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have h2 : IsUnit (2 : ZMod p) := by
    rw [isUnit_iff_ne_zero]
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  have hcop2 : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)
  have hMo := Mo_thm_holds false q p 2 hq hp.two_le le_rfl (by rw [mul_comm]; exact hcop)
  simp only [Bool.false_eq_true, ite_false] at hMo
  obtain ⟨n₀, hn₀⟩ := hMo
  have hDpos : (1 : ℝ) ≤ (Dm p : ℝ) := by exact_mod_cast ThmM.Dm_pos p hp.two_le
  have hεMpos : 0 < epsMo 2 q (2 ^ Dm p) := MAcc.macc_epsMo_pos (by norm_num) (by omega) Nat.one_le_two_pow
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    linarith
  obtain ⟨N1, hN1⟩ := exists_nat_ge (2 * (Dm p : ℝ) / epsMo 2 q (2 ^ Dm p) * Real.log (4 * p))
  refine ⟨epsMo 2 q (2 ^ Dm p) / (2 * Dm p * ((p : ℝ) - 1)), by positivity, max n₀ N1,
    fun n s R A hn hRne hRu hcomp => ?_⟩
  obtain ⟨a, w, B, hC⟩ := hcomp
  -- the top gate, through the Chinese remainder theorem
  let e := ZMod.chineseRemainder hcop2
  let A' : Set (ZMod 2 × ZMod p) := {z | e.symm z ∈ A}
  let S2 : BVec n → ZMod 2 := fun x => ∑ j, (a j : ZMod 2) * (if modGate1 2 (w j) (B j) x then 1 else 0)
  let Sp : BVec n → ZMod p := fun x => ∑ j, (a j : ZMod p) * (if modGate1 2 (w j) (B j) x then 1 else 0)
  have htop : ∀ x, modTop (2 * p) A a (fun j => modGate1 2 (w j) (B j) x) ↔ (S2 x, Sp x) ∈ A' := fun x => by
    have he : e (∑ j, (a j : ZMod (2 * p)) * (if modGate1 2 (w j) (B j) x then 1 else 0)) = (S2 x, Sp x) := by
      refine Prod.ext ?_ ?_
      · exact hom_topSum ((RingHom.fst (ZMod 2) (ZMod p)).comp e.toRingHom) a _
      · exact hom_topSum ((RingHom.snd (ZMod 2) (ZMod p)).comp e.toRingHom) a _
    unfold modTop
    show _ ∈ A ↔ e.symm (S2 x, Sp x) ∈ A
    rw [← he, RingEquiv.symm_apply_apply]
  -- the parity of the top sum, and Fermat's little theorem
  obtain ⟨β₀, w', hS2⟩ := sum_mod2 a w B
  let Z : Finset (ZMod 2 × ZMod p) := Finset.univ.filter (· ∈ A')
  let F : BVec n → ZMod p := fun x =>
    ∑ z ∈ Z, (if β₀ + par w' x = z.1 then 1 else 0) * (1 - (Sp x - z.2) ^ (p - 1))
  have hF : ∀ x, F x ≠ 0 ↔ (S2 x, Sp x) ∈ A' := fun x => by
    have hterm : ∀ z : ZMod 2 × ZMod p,
        (if β₀ + par w' x = z.1 then (1 : ZMod p) else 0) * (1 - (Sp x - z.2) ^ (p - 1)) =
          if (S2 x, Sp x) = z then 1 else 0 := fun z => by
      rw [fermat_ind, ← hS2 x]
      by_cases h1 : S2 x = z.1 <;> by_cases h3 : Sp x - z.2 = 0
      · rw [ite_eq_left h1, ite_eq_left h3, ite_eq_left (Prod.ext h1 (sub_eq_zero.mp h3))]
        ring
      · rw [ite_eq_right h3, ite_eq_right (fun h => h3 (sub_eq_zero.mpr (congrArg Prod.snd h)))]
        ring
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (congrArg Prod.fst h))]
        ring
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (congrArg Prod.fst h))]
        ring
    show (∑ z ∈ Z, _) ≠ 0 ↔ _
    rw [Finset.sum_congr rfl fun z _ => hterm z, Finset.sum_ite_eq]
    by_cases hz : (S2 x, Sp x) ∈ Z
    · rw [ite_eq_left hz]
      exact ⟨fun _ => (Finset.mem_filter.mp hz).2, fun _ => one_ne_zero⟩
    · rw [ite_eq_right hz]
      exact ⟨fun h => absurd rfl h, fun h => absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩) hz⟩
  -- `F` is a combination of odd-parity gates
  have hSp : Comb p n (Finset.univ.card * 1) Sp :=
    Comb.finsum Finset.univ _ fun j _ => (gate_comb p (w j) (B j)).smul (a j : ZMod p)
  have hFc : Comb p n (Z.card * (1 + powBound (Finset.univ.card * 1) (p - 1) +
      1 * powBound (Finset.univ.card * 1) (p - 1))) F :=
    Comb.finsum Z _ fun z _ =>
      (ind_comb p β₀ z.1 w').mul h2 (((hSp.sub_const z.2).pow h2 (p - 1)).const_sub 1)
  obtain ⟨s', hs', a', w'', B', hcirc⟩ := hFc.circuit
  have hcomp' : ModModComputesModqR q p 2 n s' R :=
    ⟨a', {0}ᶜ, w'', B', Or.inr rfl, fun x => (hcirc x).trans ((hF x).trans ((htop x).symm.trans (hC x)))⟩
  have hbound := hn₀ n s' R (le_of_max_le_left hn) hRne hRu hcomp'
  -- the size of the new circuit
  have hK := powBound_add_one ((Finset.univ : Finset (Fin s)).card * 1) (p - 1)
  rw [Finset.card_univ, Fintype.card_fin, mul_one] at hK
  have hZ : Z.card ≤ 2 * p := by
    calc Z.card ≤ (Finset.univ : Finset (ZMod 2 × ZMod p)).card := Finset.card_filter_le _ _
      _ = 2 * p := by rw [Finset.card_univ, Fintype.card_prod, ZMod.card, ZMod.card]
  have hsize : s' + 1 ≤ 4 * p * (s + 1) ^ (p - 1) := by
    rw [Finset.card_univ, Fintype.card_fin, mul_one] at hs'
    set K := powBound s (p - 1)
    have h1 : Z.card * (1 + K + 1 * K) ≤ 2 * p * (1 + K + 1 * K) := Nat.mul_le_mul_right _ hZ
    rw [← hK]
    nlinarith
  have hsizeR : ((s' : ℝ) + 1) ≤ 4 * p * ((s : ℝ) + 1) ^ (p - 1) := by exact_mod_cast hsize
  -- the asymptotics
  set εM := epsMo 2 q (2 ^ Dm p)
  set D : ℝ := (Dm p : ℝ)
  have hD0 : D ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos hDpos)
  have hεM0 : εM ≠ 0 := hεMpos.ne'
  set t : ℝ := εM * n / (2 * D) with ht
  have hexp : Real.exp (εM * n / D) = Real.exp t * Real.exp t := by
    rw [← Real.exp_add, ht]
    congr 1
    field_simp
    ring
  have hN : (N1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have h4p : 4 * (p : ℝ) ≤ Real.exp t := by
    have hlog : Real.log (4 * p) ≤ t := by
      have h1 : 2 * D / εM * Real.log (4 * p) ≤ n := hN1.trans hN
      have h2' : Real.log (4 * p) ≤ εM * n / (2 * D) := by
        rw [le_div_iff₀ (by positivity)]
        have h3 := mul_le_mul_of_nonneg_left h1 hεMpos.le
        have h4 : εM * (2 * D / εM * Real.log (4 * p)) = Real.log (4 * p) * (2 * D) := by
          field_simp
        linarith [h3, h4]
      rw [ht]
      exact h2'
    calc 4 * (p : ℝ) = Real.exp (Real.log (4 * p)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp t := Real.exp_le_exp.mpr hlog
  have hX : Real.exp t ≤ ((s : ℝ) + 1) ^ (p - 1) := by
    have hpos := Real.exp_pos t
    have hX0 : (0 : ℝ) ≤ ((s : ℝ) + 1) ^ (p - 1) := pow_nonneg (by positivity) _
    have h1 : Real.exp t * Real.exp t ≤ 4 * p * ((s : ℝ) + 1) ^ (p - 1) := by
      rw [← hexp]
      exact hbound.trans hsizeR
    have h3 : 4 * (p : ℝ) * ((s : ℝ) + 1) ^ (p - 1) ≤ Real.exp t * ((s : ℝ) + 1) ^ (p - 1) :=
      mul_le_mul_of_nonneg_right h4p hX0
    exact le_of_mul_le_mul_left (h1.trans h3) hpos
  have hlogX : t ≤ ((p : ℝ) - 1) * Real.log ((s : ℝ) + 1) := by
    have := (Real.le_log_iff_exp_le (by positivity)).mpr hX
    rwa [Real.log_pow, Nat.cast_sub (by omega), Nat.cast_one] at this
  rw [← Real.exp_log (by positivity : (0 : ℝ) < (s : ℝ) + 1)]
  apply Real.exp_le_exp.mpr
  rw [show εM / (2 * D * ((p : ℝ) - 1)) * n = t / ((p : ℝ) - 1) by rw [ht]; field_simp]
  rw [div_le_iff₀ hp1]
  linarith

end EpRigidity
