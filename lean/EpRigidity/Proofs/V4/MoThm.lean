import EpRigidity.Proofs.V4.MoCover

/-!
# Theorem 3.40 from Lemma 3.42

* `card_not_generic1` (the genericity count in the proof of Theorem 3.40): at most
  `2 (c|𝒥|)² e^{−k/(5000c²)} 2^k` subsets of `[k]` are not generic for `𝒥` in the sense of
  Definition 3.41 (Hoeffding's inequality and a union bound over the sets `T`).
* `two_epsMo_le`: `2ε ≤ 1/(10⁴c²)` for the constant `ε` of Theorem 3.40.
* `Mo_thm_of_osl : Mo_lem_osl → Mo_thm`: the covers of the top sum are Young sums of
  `m'`-periodic pieces that vanish on a residue class of `|x|` modulo `q`, hence (Lemma 3.42) at
  every generic `x`; generic sets have density close to `1`, while the set covered by the supports
  of the covers contains a whole residue class, which has density at least `2^{−(q−1)}`.
-/

open Finset

namespace EpRigidity

namespace MoThm

open ThmM MwCover MoCover

/-- One set `T`: at most `2 e^{−k/(5000c²)} 2^k` sets `x` violate the genericity condition on `T`. -/
theorem card_bad_T (k c : ℕ) (hc : 0 < c) (T : Finset (Fin k)) :
    ((univ.filter fun x : Finset (Fin k) =>
        eta * T.card + L0 k c < |((T ∩ x).card : ℝ) - T.card / 2|).card : ℝ) ≤
      2 * Real.exp (-(k / (5000 * (c : ℝ) ^ 2))) * 2 ^ k := by
  have hl0 : 0 ≤ eta * T.card + L0 k c := by unfold eta L0; positivity
  rcases T.eq_empty_or_nonempty with hT | hT
  · subst hT
    rw [Finset.filter_false_of_mem]
    · simp only [Finset.card_empty, Nat.cast_zero]
      positivity
    · intro x _ hbad
      have hL : (0 : ℝ) ≤ L0 k c := by unfold L0; positivity
      simp only [Finset.empty_inter, Finset.card_empty, Nat.cast_zero, zero_div, sub_zero,
        abs_zero, mul_zero, zero_add] at hbad
      linarith
  · have hTpos : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
    calc ((univ.filter fun x : Finset (Fin k) =>
          eta * T.card + L0 k c < |((T ∩ x).card : ℝ) - T.card / 2|).card : ℝ)
        ≤ 2 * 2 ^ k * Real.exp (-(2 * (eta * T.card + L0 k c) ^ 2 / T.card)) :=
          two_sided_tail k T _ hl0
      _ ≤ 2 * 2 ^ k * Real.exp (-(k / (5000 * (c : ℝ) ^ 2))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Real.exp_le_exp, neg_le_neg_iff]
          exact eta_L0_bound k c hc T.card hTpos
      _ = 2 * Real.exp (-(k / (5000 * (c : ℝ) ^ 2))) * 2 ^ k := by ring

open Classical in
/-- **The genericity count** (proof of Theorem 3.40): at most `2 (c|𝒥|)² e^{−k/(5000c²)} 2^k`
subsets of `[k]` are not generic for `𝒥`. -/
theorem card_not_generic1 (k c : ℕ) (hc : 0 < c) {ι : Type*} (𝒥 : Finset ι)
    (lab : ι → Fin k → Fin c) :
    ((univ.filter fun x : Finset (Fin k) => ¬ Generic1 𝒥 lab x).card : ℝ) ≤
      2 * ((c : ℝ) * 𝒥.card) ^ 2 * Real.exp (-(k / (5000 * (c : ℝ) ^ 2))) * 2 ^ k := by
  classical
  let idx := (𝒥 ×ˢ 𝒥) ×ˢ (univ : Finset (Fin c × Fin c))
  let Tset : (ι × ι) × (Fin c × Fin c) → Finset (Fin k) := fun t =>
    blk (lab t.1.1) t.2.1 ∩ blk (lab t.1.2) t.2.2
  have hsub : (univ.filter fun x : Finset (Fin k) => ¬ Generic1 𝒥 lab x) ⊆
      idx.biUnion fun t => univ.filter fun x : Finset (Fin k) =>
        eta * (Tset t).card + L0 k c < |(((Tset t) ∩ x).card : ℝ) - (Tset t).card / 2| := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    unfold Generic1 at hx
    dsimp only at hx
    push Not at hx
    obtain ⟨J, hJ, J', hJ', b, b', hbad⟩ := hx
    exact ⟨((J, J'), (b, b')), by simp [idx, hJ, hJ'], hbad⟩
  have hcard : (idx.card : ℝ) = ((c : ℝ) * 𝒥.card) ^ 2 := by
    simp only [idx, Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  calc ((univ.filter fun x : Finset (Fin k) => ¬ Generic1 𝒥 lab x).card : ℝ)
      ≤ ∑ t ∈ idx, ((univ.filter fun x : Finset (Fin k) =>
          eta * (Tset t).card + L0 k c <
            |(((Tset t) ∩ x).card : ℝ) - (Tset t).card / 2|).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ idx, 2 * Real.exp (-(k / (5000 * (c : ℝ) ^ 2))) * 2 ^ k :=
        Finset.sum_le_sum fun t _ => card_bad_T k c hc _
    _ = 2 * ((c : ℝ) * 𝒥.card) ^ 2 * Real.exp (-(k / (5000 * (c : ℝ) ^ 2))) * 2 ^ k := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
        ring

/-- `2ε ≤ 1/(10⁴c²)` for the constant `ε` of Theorem 3.40. -/
theorem two_epsMo_le (m' q c : ℕ) (hm' : 2 ≤ m') (hq : 1 ≤ q) (hc : 1 ≤ c) :
    2 * epsMo m' q c ≤ 1 / (10 ^ 4 * (c : ℝ) ^ 2) := by
  unfold epsMo
  have hm'R : (2 : ℝ) ≤ m' := by exact_mod_cast hm'
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h93 : (0.93 : ℝ) ^ m' ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h93' : (0 : ℝ) ≤ 0.93 ^ m' := by positivity
  have hα0 : (0 : ℝ) ≤ 0.24 * 0.93 ^ m' / m' := by positivity
  have hα : (0.24 : ℝ) * 0.93 ^ m' / m' ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hα2 : ((0.24 : ℝ) * 0.93 ^ m' / m') ^ 2 ≤ 1 / 4 := by nlinarith
  have hcc : (c : ℝ) ^ 2 ≤ (c : ℝ) ^ (4 * m') := pow_le_pow_right₀ hc1 (by omega)
  have h4 : (1 : ℝ) ≤ 4 ^ m' := one_le_pow₀ (by norm_num)
  have hQ : (1 : ℝ) ≤ ((m' : ℝ) + 2) * q * 4 ^ m' := by
    have h1 : (1 : ℝ) ≤ (m' : ℝ) + 2 := by linarith
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ ((m' : ℝ) + 2) * q * 4 ^ m' := by gcongr
  have hden : 10 ^ 4 * (c : ℝ) ^ 2 ≤
      10 ^ 4 * ((m' : ℝ) + 2) * q * 4 ^ m' * (c : ℝ) ^ (4 * m') := by
    have := mul_le_mul hQ hcc (by positivity) (by positivity)
    nlinarith
  have hε : ((0.24 : ℝ) * 0.93 ^ m' / m') ^ 2 /
      (10 ^ 4 * ((m' : ℝ) + 2) * q * 4 ^ m' * (c : ℝ) ^ (4 * m')) ≤
      (1 / 4) / (10 ^ 4 * (c : ℝ) ^ 2) :=
    div_le_div₀ (by norm_num) hα2 (by positivity) hden
  have hX : (0 : ℝ) < 1 / (10 ^ 4 * (c : ℝ) ^ 2) := by positivity
  have e : (1 / 4 : ℝ) / (10 ^ 4 * (c : ℝ) ^ 2) = 1 / 4 * (1 / (10 ^ 4 * (c : ℝ) ^ 2)) := by
    ring
  rw [e] at hε
  linarith

open Classical in
/-- **Theorem 3.40 from Lemma 3.42.** -/
theorem Mo_thm_of_osl (h : Mo_lem_osl) : Mo_thm := by
  intro useD' q m m' hq hm hm' hcop D c
  have hD1 : 1 ≤ D := D_ge_one useD' m hm
  have hc2 : 2 ≤ c := le_trans hm' (Nat.le_self_pow (by omega) m')
  have hc1 : 1 ≤ c := by omega
  have hcop' : Nat.Coprime m' q := (Nat.Coprime.coprime_mul_left_right hcop).symm
  have hpq : ∀ p ∈ m.primeFactors, ¬ p ∣ q := fun p hp hpq => by
    have hpq' := Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
      (Nat.Coprime.coprime_mul_right_right hcop).symm
    exact (Nat.prime_of_mem_primeFactors hp).one_lt.ne'
      (Nat.eq_one_of_dvd_coprimes hpq' (dvd_refl p) hpq)
  obtain ⟨k₀, hk₀⟩ := h q m' c hq hm' hcop' hc2
  set ε : ℝ := epsMo m' q c with hεdef
  have hε : 2 * ε ≤ 1 / (10 ^ 4 * (c : ℝ) ^ 2) := two_epsMo_le m' q c hm' (by omega) hc1
  set K : ℝ := 2 * (c : ℝ) ^ 2 * (m : ℝ) ^ 2 * 2 ^ (q - 1) with hKdef
  refine ⟨max k₀ (max (q - 1) (⌈10 ^ 4 * (c : ℝ) ^ 2 * Real.log K⌉₊ + 1)),
    fun n s R hn hR0 hR1 hcomp => ?_⟩
  rw [max_le_iff, max_le_iff] at hn
  obtain ⟨hnk, hnq, hnlog⟩ := hn
  by_contra hlt
  push Not at hlt
  have hsD := pow_le_exp_of_lt hD1 ε hlt
  obtain ⟨a, A, w, B, hA, hf⟩ := hcomp
  -- the top gate
  obtain ⟨r₀, r₁, hr₀, hr₁⟩ :=
    top_cases1 hq (fun j x => modGate1 m' (w j) (B j) x) a A hA R hR0 hR1 hf
  -- the covers
  have : NeZero m' := ⟨by omega⟩
  have hY : GateYoungP (fun j (x : BVec n) (_ : BVec n) => modGate1 m' (w j) (B j) x) D c m' :=
    gateYoung_lin _ w (fun _ _ => 0) B (fun j x y => by rw [add_zero]; exact modGate1_iff _ _ _)
  obtain ⟨Rr, 𝒥, lab, φ, hRr, hRp, hJ, hper, hcov, hvan⟩ := covers hm hc1 useD' le_rfl _ hY a
  set y₀ : BVec n := fun _ => 0 with hy₀
  have hJR : ∀ r ∈ Rr, ((𝒥 r).card : ℝ) ≤ Real.exp (ε * n) := fun r hr =>
    le_trans (by exact_mod_cast hJ r hr) hsD
  -- by Lemma 3.42, the covers vanish at generic sets
  have hgen : ∀ r ∈ Rr, ∀ X : Finset (Fin n), Generic1 (𝒥 r) (lab r) X →
      youngSum (𝒥 r) (lab r) (φ r y₀) X = 0 := by
    intro r hr X hX
    have hp := hRp r hr
    refine hk₀ r.1 (Nat.prime_of_mem_primeFactors hp) (hpq r.1 hp) n hnk (Fin s →₀ ℕ) (𝒥 r)
      (lab r) (φ r y₀) (fun J _ => hper r hr y₀ J) (hJR r hr) r₀ (fun U hU => ?_) X hX
    have hu : supp ((suppEquiv n).symm U) = U := (suppEquiv n).apply_symm_apply U
    rw [← hu]
    exact hvan _ y₀ (hr₀ _ (by rw [hu]; exact hU)) r hr
  -- the set where the top sum is not divisible by `m`
  set L : BVec n → ℤ := fun x => ∑ j, a j * (if modGate1 m' (w j) (B j) x then (1 : ℤ) else 0)
    with hLdef
  set E : ℝ := Real.exp (-(n / (10 ^ 4 * (c : ℝ) ^ 2))) with hEdef
  have hsub : (univ.filter fun x : BVec n => ¬ (m : ℤ) ∣ L x) ⊆
      Rr.biUnion fun r => univ.filter fun x : BVec n => ¬ Generic1 (𝒥 r) (lab r) (supp x) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨r, hr, hne⟩ := hcov x y₀ hx
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨r, hr, fun hg => hne (hgen r hr _ hg)⟩
  have hupper : ((univ.filter fun x : BVec n => ¬ (m : ℤ) ∣ L x).card : ℝ) ≤
      (m : ℝ) ^ 2 * (2 * (c : ℝ) ^ 2 * E * 2 ^ n) := by
    calc ((univ.filter fun x : BVec n => ¬ (m : ℤ) ∣ L x).card : ℝ)
        ≤ ∑ r ∈ Rr, ((univ.filter fun x : BVec n =>
            ¬ Generic1 (𝒥 r) (lab r) (supp x)).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ Rr, 2 * (c : ℝ) ^ 2 * E * 2 ^ n := by
          refine Finset.sum_le_sum fun r hr => ?_
          rw [card_supp_filter (fun X => ¬ Generic1 (𝒥 r) (lab r) X)]
          have h1 := card_not_generic1 n c (by omega) (𝒥 r) (lab r)
          have h2 := rare_bound hc1 ε ((𝒥 r).card : ℝ) hε (Nat.cast_nonneg _) (hJR r hr)
          calc _ ≤ 2 * ((c : ℝ) * (𝒥 r).card) ^ 2 * Real.exp (-(n / (5000 * (c : ℝ) ^ 2))) *
                2 ^ n := h1
            _ = 2 * (((c : ℝ) * (𝒥 r).card) ^ 2 * Real.exp (-(n / (5000 * (c : ℝ) ^ 2)))) *
                2 ^ n := by ring
            _ ≤ 2 * ((c : ℝ) ^ 2 * E) * 2 ^ n := by gcongr
            _ = 2 * (c : ℝ) ^ 2 * E * 2 ^ n := by ring
      _ = Rr.card * (2 * (c : ℝ) ^ 2 * E * 2 ^ n) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) ^ 2 * (2 * (c : ℝ) ^ 2 * E * 2 ^ n) := by
          gcongr
          exact_mod_cast hRr
  -- it contains a residue class
  have hlower : (2 : ℝ) ^ n ≤
      ((univ.filter fun x : BVec n => ¬ (m : ℤ) ∣ L x).card : ℝ) * 2 ^ (q - 1) := by
    have h1 := card_bvec_level_ge n q r₁ (by omega) hnq
    have h2 : (univ.filter fun x : BVec n => (supp x).card % q = r₁ % q) ⊆
        univ.filter fun x : BVec n => ¬ (m : ℤ) ∣ L x := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hr₁ x hx
    have h3 := Nat.mul_le_mul_right (2 ^ (q - 1)) (Finset.card_le_card h2)
    exact_mod_cast h1.trans h3
  -- contradiction
  refine exp_contra hc1 K ?_ (lt_of_ceil_add_one_le hnlog)
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have := hlower.trans (mul_le_mul_of_nonneg_right hupper (by positivity))
  rw [hKdef, ← hEdef]
  nlinarith

end MoThm

end EpRigidity
