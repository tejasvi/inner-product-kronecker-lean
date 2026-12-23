import EpRigidity.F82.R1.Cor3

/-!
# Corollary 7.2 (Section 7 of arXiv:2612.00720v7)

"Let `m ≥ 2`, let `q ≥ 2` have a prime factor that does not divide `m`, and let `d ≥ 0`. There are `c > 0` and
`k₀`, depending only on `q`, `m`, `d` and `c₀`, such that for `k ≥ k₀` every `MOD_m^A ∘ AC⁰_d ∘ 𝒢` circuit
computing `IP_q` or its negation on `{0,1}^k × {0,1}^k` has at least `2^{c k^{1/(2d+2)}}` gates."

`IP_q` is the record's `IPq q` (`⟨x, y⟩ ≡ 0 (mod q)`).  The proof is the projection of the paper: for a prime
`r ∣ q`, `r ∤ m`, `s = q/r` and `h = ⌊k/k₁⌋`, substituting `X(x)`, `Y(y)` (`Cor3.lean`) into a circuit for
`IP_q` (or, after complementing the accepting set, for its negation) gives a circuit of the same size for `f_r`
on `(b h)`-bit encodings, `b = ⌈log₂ r⌉`; its symmetric gates satisfy the literal bound with exponent
`c₀ + 1` once `h` is large ("literal repetitions in symmetric gates grow by a factor `O_q(1)`"), so Theorem 7.1
applies with `c₀ + 1`, using Williams' Lemma 6.1 for that exponent (`W_lem61 (c₀ + 1)`).
-/

namespace EpRigidity.R1

open Finset

/-- **Corollary 7.2** (from the cited results of Williams as named hypotheses).

Lemma 6.1 is used with literal exponent `c₀ + 1` (`W_lem61 (c₀ + 1)`; Williams' lemma allows any
`poly(n + S)` literal repetitions), because the substitution multiplies the literal repetitions by the
factor `b s r = O_q(1)`.  As for Theorem 7.1, the output gate reads the gates below it without negations;
negated output wires are covered by `a_j ↦ -a_j`, `A ↦ A - a_j`.  The literal-bound exponent `c₀` is a
natural number.  The paper's "In particular" sentence (`MOD_6^A ∘ THR` circuits for `IP_q`, `q` coprime to
`6`, need `2^{Ω(√k)}` gates) is the instance `m = 6`, `d = 0`, `c₀ = 0`, `r = q.minFac` of `cor72`: for
circuits whose bottom gates are threshold gates, `InG` holds trivially. -/
theorem cor72 (c₀ : ℕ) (hW1 : W_thm1_Zr) (hW51 : W_lem51) (hW61 : W_lem61 (c₀ + 1))
    (m q d : ℕ) (hm : 2 ≤ m) (hq : 2 ≤ q) (hqm : ∃ r, r.Prime ∧ r ∣ q ∧ ¬ r ∣ m) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ C : ModCirc k d m, C.InG c₀ → Eliminable m C.A →
        ((∀ x y : BVec k, C.out x y ↔ IPq q x y) ∨ (∀ x y : BVec k, C.out x y ↔ ¬ IPq q x y)) →
        (2 : ℝ) ^ (c * (k : ℝ) ^ ((1 : ℝ) / (2 * d + 2))) ≤ C.size := by
  obtain ⟨r, hr, hrq, hrm⟩ := hqm
  have hrF : Fact r.Prime := ⟨hr⟩
  have hr0 : 0 < r := hr.pos
  obtain ⟨s, hs_def⟩ : ∃ s, s = q / r := ⟨_, rfl⟩
  have hq_eq : q = s * r := by
    rw [hs_def]
    exact (Nat.div_mul_cancel hrq).symm
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · rw [h0, zero_mul] at hq_eq
      omega
    · exact h0
  have hb1 : 1 ≤ bitsPer r := Nat.clog_pos (by norm_num) hr.one_lt
  -- `k₁ ≥ 1`
  have hK1 : 1 ≤ K71 r s (bitsPer r) := by
    have hterm : s * cmul r (((⟨0, hb1⟩ : Fin (bitsPer r)) : ℕ) + ((⟨0, hb1⟩ : Fin (bitsPer r)) : ℕ)) = s := by
      simp [cmul, Nat.mod_eq_of_lt hr.one_lt]
    unfold K71
    calc 1 ≤ s := hs
      _ = s * cmul r (((⟨0, hb1⟩ : Fin (bitsPer r)) : ℕ) + ((⟨0, hb1⟩ : Fin (bitsPer r)) : ℕ)) :=
          hterm.symm
      _ ≤ ∑ t' : Fin (bitsPer r), s * cmul r (((⟨0, hb1⟩ : Fin (bitsPer r)) : ℕ) + t') :=
          Finset.single_le_sum (f := fun t' : Fin (bitsPer r) =>
            s * cmul r (((⟨0, hb1⟩ : Fin (bitsPer r)) : ℕ) + t')) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ _)
      _ ≤ ∑ t : Fin (bitsPer r), ∑ t' : Fin (bitsPer r), s * cmul r ((t : ℕ) + t') :=
          Finset.single_le_sum (f := fun t : Fin (bitsPer r) =>
            ∑ t' : Fin (bitsPer r), s * cmul r ((t : ℕ) + t')) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ _)
  -- Theorem 7.1 for `r`, with literal exponent `c₀ + 1`
  obtain ⟨c, hc, n₀, hthm⟩ := thm71 (c₀ + 1) hW1 hW51 hW61 r hr m hm hrm d
  have hK1r : (1:ℝ) ≤ (K71 r s (bitsPer r) : ℝ) := by exact_mod_cast hK1
  have h2K : (0:ℝ) < 2 * (K71 r s (bitsPer r) : ℝ) := by linarith
  have hα : (0:ℝ) < (1:ℝ) / (2 * d + 2) := by positivity
  have h2Kα : (0:ℝ) < (2 * (K71 r s (bitsPer r) : ℝ)) ^ ((1:ℝ) / (2 * d + 2)) :=
    Real.rpow_pos_of_pos h2K _
  refine ⟨c / (2 * (K71 r s (bitsPer r) : ℝ)) ^ ((1:ℝ) / (2 * d + 2)), div_pos hc h2Kα,
    K71 r s (bitsPer r) *
      (max (max n₀ (bitsPer r * (s * r) * (2 * K71 r s (bitsPer r)) ^ c₀)) 1 + 1),
    fun k hk C hC hA hcomp => ?_⟩
  -- a circuit for `IP_q`
  obtain ⟨C₀, hC₀G, hC₀A, hC₀s, hC₀out⟩ : ∃ C₀ : ModCirc k d m, C₀.InG c₀ ∧ Eliminable m C₀.A ∧
      C₀.size = C.size ∧ ∀ x y : BVec k, C₀.out x y ↔ IPq q x y := by
    rcases hcomp with h1 | h2
    · exact ⟨C, hC, hA, rfl, h1⟩
    · exact ⟨C.compl, C.compl_InG hC, eliminable_compl hA, rfl,
        fun x y => (C.compl_out x y).trans ((not_congr (h2 x y)).trans not_not)⟩
  -- `h = ⌊k/k₁⌋`
  obtain ⟨h, hh_def⟩ : ∃ h, h = k / K71 r s (bitsPer r) := ⟨_, rfl⟩
  have hH : max (max n₀ (bitsPer r * (s * r) * (2 * K71 r s (bitsPer r)) ^ c₀)) 1 + 1 ≤ h := by
    rw [hh_def]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hk)
  have hh1 : 1 ≤ h := le_trans (le_trans (le_max_right _ _) (Nat.le_succ _)) hH
  have hhn₀ : n₀ ≤ h :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (Nat.le_succ _)) hH
  have hhD : bitsPer r * (s * r) * (2 * K71 r s (bitsPer r)) ^ c₀ ≤ h :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (Nat.le_succ _)) hH
  have hhk : h * K71 r s (bitsPer r) ≤ k := by
    rw [hh_def]
    exact Nat.div_mul_le_self k _
  have hcard : Fintype.card (Pos r s (bitsPer r) h) ≤ k := by
    rw [card_Pos]
    exact hhk
  have hn : h ≤ bitsPer r * h := Nat.le_mul_of_pos_left h hb1
  -- `k ≤ 2 k₁ n`
  have hk2 : k ≤ 2 * K71 r s (bitsPer r) * (bitsPer r * h) := by
    have e1 : K71 r s (bitsPer r) * h + k % K71 r s (bitsPer r) = k := by
      rw [hh_def]
      exact Nat.div_add_mod k _
    have e2 : k % K71 r s (bitsPer r) < K71 r s (bitsPer r) := Nat.mod_lt k (by omega)
    have h1 : k < K71 r s (bitsPer r) * h + K71 r s (bitsPer r) := by omega
    have h2 : K71 r s (bitsPer r) * h + K71 r s (bitsPer r) ≤ 2 * K71 r s (bitsPer r) * h := by
      have : K71 r s (bitsPer r) ≤ K71 r s (bitsPer r) * h := Nat.le_mul_of_pos_right _ hh1
      linarith
    have h3 : 2 * K71 r s (bitsPer r) * h ≤ 2 * K71 r s (bitsPer r) * (bitsPer r * h) :=
      Nat.mul_le_mul_left _ hn
    omega
  -- the substituted circuit for `f_r`
  set C' : ModCirc (bitsPer r * h) d m :=
    C₀.subst (sigma71 r s (b := bitsPer r) (h := h) (k := k) bitX)
      (sigma71 r s (b := bitsPer r) (h := h) (k := k) bitY) with hC'def
  have hC'comp : C'.Computes (ValidEnc r) (fR r) := by
    intro x y _ _
    rw [hC'def, ModCirc.subst_out, hC₀out, hq_eq]
    exact ipq_proj_iff hcard hs x y
  have hDx : ∀ l, (univ.filter fun j => sigma71 r s (b := bitsPer r) (h := h) (k := k) bitX j =
      some l).card ≤ bitsPer r * (s * r) := fun l =>
    (card_pre_sigma71 hcard bitX l).le.trans (card_bitX_le hr0 l)
  have hDy : ∀ l, (univ.filter fun j => sigma71 r s (b := bitsPer r) (h := h) (k := k) bitY j =
      some l).card ≤ bitsPer r * (s * r) := fun l =>
    (card_pre_sigma71 hcard bitY l).le.trans (card_bitY_le hr0 l)
  have hb : bitsPer r * (s * r) * (k + C₀.size) ^ c₀ ≤ (bitsPer r * h + C₀.size) ^ (c₀ + 1) := by
    have hS : C₀.size ≤ 2 * K71 r s (bitsPer r) * C₀.size := Nat.le_mul_of_pos_left _ (by omega)
    have hkS : k + C₀.size ≤ 2 * K71 r s (bitsPer r) * (bitsPer r * h + C₀.size) := by
      calc k + C₀.size ≤ 2 * K71 r s (bitsPer r) * (bitsPer r * h) +
            2 * K71 r s (bitsPer r) * C₀.size := Nat.add_le_add hk2 hS
        _ = 2 * K71 r s (bitsPer r) * (bitsPer r * h + C₀.size) := by ring
    have hpow : (k + C₀.size) ^ c₀ ≤ (2 * K71 r s (bitsPer r)) ^ c₀ * (bitsPer r * h + C₀.size) ^ c₀ := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left hkS c₀
    have hD : bitsPer r * (s * r) * (2 * K71 r s (bitsPer r)) ^ c₀ ≤ bitsPer r * h + C₀.size :=
      le_trans hhD (le_trans hn (Nat.le_add_right _ _))
    calc bitsPer r * (s * r) * (k + C₀.size) ^ c₀
        ≤ bitsPer r * (s * r) * ((2 * K71 r s (bitsPer r)) ^ c₀ * (bitsPer r * h + C₀.size) ^ c₀) :=
          Nat.mul_le_mul_left _ hpow
      _ = bitsPer r * (s * r) * (2 * K71 r s (bitsPer r)) ^ c₀ * (bitsPer r * h + C₀.size) ^ c₀ := by
          ring
      _ ≤ (bitsPer r * h + C₀.size) * (bitsPer r * h + C₀.size) ^ c₀ := Nat.mul_le_mul_right _ hD
      _ = (bitsPer r * h + C₀.size) ^ (c₀ + 1) := by ring
  have hC'G : C'.InG (c₀ + 1) := by
    rw [hC'def]
    exact C₀.subst_InG _ _ hDx hDy hb hC₀G
  have hsize := hthm h (le_trans hhn₀ hn) C' hC'G hC₀A hC'comp
  -- from `n = b h` to `k`
  have hk2r : (k : ℝ) ≤ 2 * (K71 r s (bitsPer r) : ℝ) * ((bitsPer r * h : ℕ) : ℝ) := by
    exact_mod_cast hk2
  have hkα : (k : ℝ) ^ ((1:ℝ) / (2 * d + 2)) ≤ (2 * (K71 r s (bitsPer r) : ℝ)) ^ ((1:ℝ) / (2 * d + 2)) *
      ((bitsPer r * h : ℕ) : ℝ) ^ ((1:ℝ) / (2 * d + 2)) := by
    rw [← Real.mul_rpow h2K.le (Nat.cast_nonneg _)]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hk2r hα.le
  have hexp : c / (2 * (K71 r s (bitsPer r) : ℝ)) ^ ((1:ℝ) / (2 * d + 2)) *
      (k : ℝ) ^ ((1:ℝ) / (2 * d + 2)) ≤ c * ((bitsPer r * h : ℕ) : ℝ) ^ ((1:ℝ) / (2 * d + 2)) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h2Kα]
    calc c * (k : ℝ) ^ ((1:ℝ) / (2 * d + 2))
        ≤ c * ((2 * (K71 r s (bitsPer r) : ℝ)) ^ ((1:ℝ) / (2 * d + 2)) *
            ((bitsPer r * h : ℕ) : ℝ) ^ ((1:ℝ) / (2 * d + 2))) := mul_le_mul_of_nonneg_left hkα hc.le
      _ = c * ((bitsPer r * h : ℕ) : ℝ) ^ ((1:ℝ) / (2 * d + 2)) *
            (2 * (K71 r s (bitsPer r) : ℝ)) ^ ((1:ℝ) / (2 * d + 2)) := by ring
  calc (2 : ℝ) ^ (c / (2 * (K71 r s (bitsPer r) : ℝ)) ^ ((1:ℝ) / (2 * d + 2)) *
        (k : ℝ) ^ ((1:ℝ) / (2 * d + 2)))
      ≤ (2 : ℝ) ^ (c * ((bitsPer r * h : ℕ) : ℝ) ^ ((1:ℝ) / (2 * d + 2))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ ≤ C'.size := hsize
    _ = C.size := by
        rw [← hC₀s]
        rfl

end EpRigidity.R1
