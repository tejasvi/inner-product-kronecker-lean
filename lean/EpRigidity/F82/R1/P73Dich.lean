import EpRigidity.F82.R1.P73Elim

/-!
# The dichotomy of Remark 7.6 (Section 7)

Remark 7.6: "With Proposition 7.3 and Remark 7.4, this decides, for the two standard accepting sets and fixed
`m` and `q`, whether `IP_q` has polynomial-size circuits:
* With accepting set `{0}`, `IP_q` has polynomial-size `MOD_m ∘ AND` circuits if every prime factor of `q`
  divides `m`. Otherwise it needs `2^{Ω(k^{1/(2d+2)})}` gates in `MOD_m ∘ AC⁰_d ∘ 𝒢` (Corollary 7.2).
* With accepting set `ℤ_m ∖ {0}`, polynomial size suffices if `q` is a power of a prime dividing `m`.
  Otherwise `2^{Ω(k^{1/(2d+2)})}` gates are needed (Corollary 7.2 and Theorem 7.5)."

Both directions are stated in the same model: the upper-bound circuits are `ModCirc k 0 m` whose bottom gates
are AND gates (rectangles, which lie in `𝒢` for every literal exponent `c₀`), and the lower bounds hold for all
`ModCirc k d m` with bottom gates in `𝒢`.  The cited results of Williams are the named hypotheses `W_thm1_ZN`
(Theorem 1, for `ℤ_n^h`; its prime case `W_thm1_Zr`, which is all `rem76_zero` uses, follows by
`W_thm1_Zr_of_ZN`), `W_lem51` and `W_lem61 (c₀ + 1)`.  The upper bounds are stated for circuits without AND/OR
layers (`d = 0`); such a circuit is also a circuit of every depth `d`, with the same gates, output and size
(`ModCirc.lift0`), so for every `d` both halves are about the class `MOD_m^A ∘ AC⁰_d ∘ 𝒢`.  The paper's sentence
"For `m = 6` and threshold gates of arbitrary weight, `IP_q` with accepting set `ℤ_6 ∖ {0}` therefore needs
`2^{Ω(√k)}` gates for every `q` that is not a power of `2` or of `3`. With accepting set `{0}`, by contrast, it
has polynomial-size circuits for every `q = 2^a 3^b`" is the instance `m = 6`, `d = 0` (`k^{1/2}`), `c₀ = 0` of
the two theorems (threshold bottom gates satisfy `InG` trivially).

* `rem76_zero` (hypothesis `W_thm1_Zr`, the prime case of Theorem 1): accepting set `{0}`: either every
  prime factor of `q` divides `m` and there are circuits with
  at most `(k+1)^{q-1} + 1` gates for every `k`, or some prime factor of `q` does not divide `m` and
  `2^{c k^{1/(2d+2)}}` gates are needed for `k ≥ k₀` (`cor72`, with `{0}` eliminable).
* `rem76_compl`: accepting set `ℤ_m ∖ {0}`: either `q` is a power of a prime dividing `m` and there are
  circuits with at most `(k+1)^{q-1} + 1` gates, or `2^{c k^{1/(2d+2)}}` gates are needed (`thm75`; for `q`
  with a prime factor not dividing `m` this case of Corollary 7.2 is also covered by Theorem 7.5).
-/

namespace EpRigidity.R1

open Finset

/-- A circuit without AND/OR layers as a circuit of depth `d`: the same bottom gates, multiplicities and
accepting set (there are no AND/OR gates, since a level in `Fin 0` cannot exist). -/
def ModCirc.lift0 {n m : ℕ} (C : ModCirc n 0 m) (d : ℕ) : ModCirc n d m where
  nb := C.nb
  bot := C.bot
  na := C.na
  lvl g := (C.lvl g).elim0
  isAnd := C.isAnd
  inB := C.inB
  inA := C.inA
  inA_lt g := (C.lvl g).elim0
  a := C.a
  A := C.A

theorem ModCirc.lift0_out {n m : ℕ} (C : ModCirc n 0 m) (d : ℕ) (x y : BVec n) :
    (C.lift0 d).out x y ↔ C.out x y := by
  classical
  unfold ModCirc.out
  have hsum : (∑ j, ((C.lift0 d).a j : ZMod m) *
      (if (C.lift0 d).val x y j then (1 : ZMod m) else 0)) =
      ∑ j, (C.a j : ZMod m) * (if C.val x y j then (1 : ZMod m) else 0) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases j with j | g
    · rfl
    · exact (C.lvl g).elim0
  rw [hsum]
  exact Iff.rfl

theorem ModCirc.lift0_size {n m : ℕ} (C : ModCirc n 0 m) (d : ℕ) : (C.lift0 d).size = C.size := rfl

theorem ModCirc.lift0_InG {n m : ℕ} (C : ModCirc n 0 m) (d c₀ : ℕ) : (C.lift0 d).InG c₀ ↔ C.InG c₀ :=
  Iff.rfl

theorem ModCirc.lift0_A {n m : ℕ} (C : ModCirc n 0 m) (d : ℕ) : (C.lift0 d).A = C.A := rfl

theorem ModCirc.lift0_isModAnd {n m : ℕ} (C : ModCirc n 0 m) (d F : ℕ) :
    (C.lift0 d).IsModAnd F ↔ C.IsModAnd F := Iff.rfl

/-- Williams' Theorem 1 for `ℤ_n^h` contains its case of prime `n`. -/
theorem W_thm1_Zr_of_ZN (hW : W_thm1_ZN) : W_thm1_Zr := by
  intro r _ h K _ ω hr
  exact hW r h K ω hr.two_le

/-- **Remark 7.6, accepting set `{0}`.** -/
theorem rem76_zero (c₀ : ℕ) (hW1 : W_thm1_Zr) (hW51 : W_lem51) (hW61 : W_lem61 (c₀ + 1))
    (m q d : ℕ) (hm : 2 ≤ m) (hq : 2 ≤ q) :
    ((∀ p : ℕ, p.Prime → p ∣ q → p ∣ m) ∧
      ∀ k : ℕ, ∃ C : ModCirc k 0 m, C.A = {0} ∧ C.IsModAnd (2 * (q - 1)) ∧ C.InG c₀ ∧
        C.size ≤ (k + 1) ^ (q - 1) + 1 ∧ ∀ x y : BVec k, C.out x y ↔ IPq q x y) ∨
    ((∃ p : ℕ, p.Prime ∧ p ∣ q ∧ ¬ p ∣ m) ∧
      ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
        ∀ C : ModCirc k d m, C.InG c₀ → C.A = {0} → (∀ x y : BVec k, C.out x y ↔ IPq q x y) →
          (2 : ℝ) ^ (c * (k : ℝ) ^ ((1 : ℝ) / (2 * d + 2))) ≤ C.size) := by
  by_cases hall : ∀ p : ℕ, p.Prime → p ∣ q → p ∣ m
  · left
    refine ⟨hall, fun k => ?_⟩
    obtain ⟨C, hA, hAnd, hnb, hG, hout⟩ := rem74_zero m q hm hq
      (fun p hp => hall p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)) k
    refine ⟨C, hA, hAnd, hG c₀, ?_, hout⟩
    show C.nb + C.na + 1 ≤ _
    rw [hAnd.1]
    omega
  · right
    obtain ⟨r, hr, hrq, hrm⟩ : ∃ r : ℕ, r.Prime ∧ r ∣ q ∧ ¬ r ∣ m := by
      by_contra hne
      exact hall fun p hp hpq => Classical.byContradiction fun hpm => hne ⟨p, hp, hpq, hpm⟩
    refine ⟨⟨r, hr, hrq, hrm⟩, ?_⟩
    obtain ⟨c, hc, k₀, hk⟩ :=
      cor72 c₀ hW1 hW51 hW61 m q d hm hq ⟨r, hr, hrq, hrm⟩
    refine ⟨c, hc, k₀, fun k hk₀ C hC hA hcomp => hk k hk₀ C hC ?_ (Or.inl hcomp)⟩
    rw [hA]
    exact eliminable_of_isCRTProduct hm (isCRTProduct_zero (by omega))

/-- **Remark 7.6, accepting set `ℤ_m ∖ {0}`.** -/
theorem rem76_compl (c₀ : ℕ) (hW1 : W_thm1_ZN) (hW51 : W_lem51) (hW61 : W_lem61 (c₀ + 1))
    (m q d : ℕ) (hm : 2 ≤ m) (hq : 2 ≤ q) :
    ((∃ p e : ℕ, p.Prime ∧ p ∣ m ∧ q = p ^ e) ∧
      ∀ k : ℕ, ∃ C : ModCirc k 0 m, C.A = {0}ᶜ ∧ C.IsModAnd (2 * (q - 1)) ∧ C.InG c₀ ∧
        C.size ≤ (k + 1) ^ (q - 1) + 1 ∧ ∀ x y : BVec k, C.out x y ↔ IPq q x y) ∨
    ((¬ ∃ p e : ℕ, p.Prime ∧ p ∣ m ∧ q = p ^ e) ∧
      ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
        ∀ C : ModCirc k d m, C.InG c₀ → C.A = {0}ᶜ → (∀ x y : BVec k, C.out x y ↔ IPq q x y) →
          (2 : ℝ) ^ (c * (k : ℝ) ^ ((1 : ℝ) / (2 * d + 2))) ≤ C.size) := by
  by_cases hpow : ∃ p e : ℕ, p.Prime ∧ p ∣ m ∧ q = p ^ e
  · left
    refine ⟨hpow, fun k => ?_⟩
    obtain ⟨p, e, hp, hpm, rfl⟩ := hpow
    obtain ⟨C, hA, hAnd, hnb, hG, hout⟩ := rem74_compl m p e hm hp hpm k
    refine ⟨C, hA, hAnd, hG c₀, ?_, hout⟩
    show C.nb + C.na + 1 ≤ _
    rw [hAnd.1]
    omega
  · right
    refine ⟨hpow, ?_⟩
    obtain ⟨c, hc, k₀, hk⟩ := thm75 c₀ hW1 hW51 hW61 m q d hm hq hpow
    refine ⟨c, hc, k₀, fun k hk₀ C hC hA hcomp => hk k hk₀ C hC (Or.inl ⟨?_, hcomp⟩)⟩
    rw [hA]
    exact isCRTProduct_compl_zero (by omega)

end EpRigidity.R1
