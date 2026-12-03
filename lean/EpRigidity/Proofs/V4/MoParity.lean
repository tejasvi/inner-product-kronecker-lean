import EpRigidity.Proofs.V4.MoCover

/-!
# Remark 3.43: parity bottom gates

For `m' = 2` (so `q` is odd) Theorem 3.14 applies directly. Fix `Y = supp y ⊆ [n]` and put
`x = u △ Yᶜ`; as `0/1` vectors, `x = u + y + 1` over `𝔽₂`. Then `|x| + |u| + |Y| = 2|u ∩ Y| + n`,
and a parity gate `[⟨w, x⟩ mod 2 ∈ B]` depends on `u` only through `|u ∩ W| mod 2`, where
`W = {i : wᵢ odd}` does not depend on `Y`. So every cover `F(u △ Yᶜ)` of the top sum is a Young sum
in `u` over pieces whose labelings do not depend on `Y`. For `t ∈ ℤ_q`, `F(u △ Yᶜ) · [|u| ≡ t]` is a
Young sum over the same pieces (as `|u|` is the sum of the block counts), and it vanishes when
`|u ∩ Y| ≡ 2⁻¹(r₀ + t + |Y| − n) (mod q)`. By Theorem 3.14, `F(u △ Yᶜ) = 0` whenever `(Y, u)` is
generic. Counting the pairs `(Y, u)` as in Lemma 3.15, and using that `u ↦ u △ Yᶜ` is a bijection
and that a residue class of `|x|` has density at least `2^{−(q−1)}`, gives `s + 1 ≥ exp(ε₀ n/D)`
with the constant `ε₀ = ε₀(2^D, q)` of Theorem 3.14, for `D = D(m)` and for `D = D'(m)`.

* `xr u y = u + y + 1`, the vector of `u △ Yᶜ`; `xr_xr`, `card_xr`;
* `gateYoung_parity`: parity gates at `u △ Yᶜ` have products that are pieces on `Y`-independent
  labelings with at most `2^D` blocks;
* `Mo_rem_parity_holds : Mo_rem_parity`.
-/

open Finset

namespace EpRigidity

namespace MoParity

open ThmM MwCover MoCover

variable {n : ℕ}

/-- The vector of `u △ Yᶜ` for `Y = supp y`: `xᵢ = uᵢ + yᵢ + 1` over `𝔽₂`. -/
def xr (u y : BVec n) : BVec n := fun i => u i + y i + 1

theorem xr_xr (u y : BVec n) : xr (xr u y) y = u := by
  funext i
  simp only [xr]
  generalize u i = a
  generalize y i = b
  fin_cases a <;> fin_cases b <;> decide

theorem bit_id (a b : Fin 2) :
    ((if a + b + 1 = 1 then 1 else 0) + (if a = 1 then 1 else 0) + (if b = 1 then 1 else 0) : ℕ) =
      2 * (if a = 1 ∧ b = 1 then 1 else 0) + 1 := by
  fin_cases a <;> fin_cases b <;> decide

/-- `|u △ Yᶜ| + |u| + |Y| = 2|u ∩ Y| + n`. -/
theorem card_xr (u y : BVec n) :
    (supp (xr u y)).card + (supp u).card + (supp y).card = 2 * (supp u ∩ supp y).card + n := by
  classical
  have h : ∀ i : Fin n, ((if xr u y i = 1 then 1 else 0) + (if u i = 1 then 1 else 0) +
      (if y i = 1 then 1 else 0) : ℕ) = 2 * (if u i = 1 ∧ y i = 1 then 1 else 0) + 1 :=
    fun i => bit_id (u i) (y i)
  have hsum := Finset.sum_congr rfl (fun i (_ : i ∈ (univ : Finset (Fin n))) => h i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
  have e1 : supp u ∩ supp y = univ.filter (fun i => u i = 1 ∧ y i = 1) := by
    ext i
    simp [supp]
  rw [e1]
  simp only [supp, Finset.card_filter]
  exact hsum

theorem bit_add (a b : Fin 2) :
    (((a + b + 1 : Fin 2) : ℕ) : ZMod 2) = ((a : ℕ) : ZMod 2) + (((b : ℕ) : ZMod 2) + 1) := by
  fin_cases a <;> fin_cases b <;> decide

/-- **Parity gates at `u △ Yᶜ`**: `⟨w, u + y + 1⟩ ≡ ⟨w, u⟩ + ⟨w, y + 1⟩ (mod 2)`, so products of at
most `D` gates are pieces in `u` on labelings that do not depend on `y`, with at most `2^D`
blocks. -/
theorem gateYoung_parity {s D : ℕ} (w : Fin s → Fin n → ℤ) (B : Fin s → Set (ZMod 2)) :
    GateYoungP (fun j (u y : BVec n) => modGate1 2 (w j) (B j) (xr u y)) D (2 ^ D) 2 :=
  gateYoung_lin _ w (fun j y => ∑ i, (w j i : ZMod 2) * (((y i : ℕ) : ZMod 2) + 1)) B
    (fun j u y => by
      rw [modGate1_iff]
      simp only [xr, bit_add, mul_add, Finset.sum_add_distrib])

open Classical in
/-- **Remark 3.43** (parity bottom gates): for `m' = 2` and `c = 2^D`,
`s + 1 ≥ exp(ε₀(c, q) n/D)` for `n ≥ n₀`, both for `D = D(m)` and for `D = D'(m)`. -/
theorem Mo_rem_parity_holds : Mo_rem_parity := by
  intro useD' q m hq hm hcop D c
  have hD1 : 1 ≤ D := D_ge_one useD' m hm
  have hc2 : 2 ≤ c := Nat.le_self_pow (by omega) 2
  have hc1 : 1 ≤ c := by omega
  have h2q : Nat.Coprime 2 q := (Nat.Coprime.coprime_mul_right_right hcop).symm
  have hpq : ∀ p ∈ m.primeFactors, ¬ p ∣ q := fun p hp hpq => by
    have hpq' := Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
      (Nat.Coprime.coprime_mul_left_right hcop).symm
    exact (Nat.prime_of_mem_primeFactors hp).one_lt.ne'
      (Nat.eq_one_of_dvd_coprimes hpq' (dvd_refl p) hpq)
  have hk0 : ∀ p ∈ m.primeFactors, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ (ι : Type) (𝒥 : Finset ι) (lab : ι → Fin k → Fin c) (φ : ι → (Fin c → ℕ) → ZMod p),
        (𝒥.card : ℝ) ≤ Real.exp (epsM c q * k) →
        ∀ (Y : Finset (Fin k)) (r : ℕ),
          (∀ u : Finset (Fin k), (u ∩ Y).card % q = r % q → youngSum 𝒥 lab φ u = 0) →
          ∀ x : Finset (Fin k), Generic 𝒥 lab Y x → youngSum 𝒥 lab φ x = 0 :=
    fun p hp => osl_holds q p c (Nat.prime_of_mem_primeFactors hp) hq (hpq p hp) hc2
  choose! k0 hk0 using hk0
  set ε : ℝ := epsM c q with hεdef
  have hε : 2 * ε ≤ 1 / (10 ^ 4 * (c : ℝ) ^ 2) := two_eps_le c q hc1 (by omega)
  set K : ℝ := 6 * (c : ℝ) ^ 2 * (m : ℝ) ^ 2 * 2 ^ (q - 1) with hKdef
  refine ⟨max (m.primeFactors.sup k0) (max (q - 1) (⌈10 ^ 4 * (c : ℝ) ^ 2 * Real.log K⌉₊ + 1)),
    fun n s R hn hR0 hR1 hcomp => ?_⟩
  rw [max_le_iff, max_le_iff] at hn
  obtain ⟨hnk, hnq, hnlog⟩ := hn
  by_contra hlt
  push Not at hlt
  have hsD := pow_le_exp_of_lt hD1 ε hlt
  obtain ⟨a, A, w, B, hA, hf⟩ := hcomp
  -- the top gate
  obtain ⟨r₀, r₁, hr₀, hr₁⟩ :=
    top_cases1 hq (fun j x => modGate1 2 (w j) (B j) x) a A hA R hR0 hR1 hf
  -- the covers, as Young sums in `u` for `x = u △ Yᶜ`
  obtain ⟨Rr, 𝒥, lab, φ, hRr, hRp, hJ, -, hcov, hvan⟩ :=
    covers hm hc1 useD' le_rfl _ (gateYoung_parity (D := D) w B) a
  have hJR : ∀ r ∈ Rr, ((𝒥 r).card : ℝ) ≤ Real.exp (ε * n) := fun r hr =>
    le_trans (by exact_mod_cast hJ r hr) hsD
  have : NeZero q := ⟨by omega⟩
  have h2 : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1 := by
    have := ZMod.coe_mul_inv_eq_one 2 h2q
    rwa [Nat.cast_ofNat] at this
  -- by Theorem 3.14, the covers vanish at generic pairs
  have hgen : ∀ r ∈ Rr, ∀ (y : BVec n) (U : Finset (Fin n)), Generic (𝒥 r) (lab r) (supp y) U →
      youngSum (𝒥 r) (lab r) (φ r y) U = 0 := by
    intro r hr y U hU
    have hp := hRp r hr
    obtain ⟨t, ht⟩ : ∃ t : ℕ, t = U.card % q := ⟨_, rfl⟩
    let ψ : (Fin s →₀ ℕ) → (Fin c → ℕ) → ZMod r.1 := fun μ cv =>
      φ r y μ cv * (if (∑ b, cv b) % q = t then 1 else 0)
    have hψ : ∀ V : Finset (Fin n), youngSum (𝒥 r) (lab r) ψ V =
        (if V.card % q = t then 1 else 0) * youngSum (𝒥 r) (lab r) (φ r y) V := by
      intro V
      unfold youngSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      simp only [ψ, sum_ct]
      ring
    have key := hk0 r.1 hp n ((Finset.le_sup hp).trans hnk) (Fin s →₀ ℕ) (𝒥 r) (lab r) ψ
      (hJR r hr) (supp y) ((2 : ZMod q)⁻¹ * ((r₀ : ZMod q) + t + (supp y).card - n)).val
      (fun V hV => ?_) U hU
    · rw [hψ U, ite_eq_left ht.symm, one_mul] at key
      exact key
    rw [hψ V]
    by_cases hVt : V.card % q = t
    · rw [ite_eq_left hVt, one_mul]
      have hu : supp ((suppEquiv n).symm V) = V := (suppEquiv n).apply_symm_apply V
      rw [← hu]
      refine hvan ((suppEquiv n).symm V) y (hr₀ _ ?_) r hr
      rw [← ZMod.natCast_eq_natCast_iff']
      have hid := congrArg (Nat.cast : ℕ → ZMod q) (card_xr ((suppEquiv n).symm V) y)
      push_cast at hid
      rw [hu] at hid
      have hV1 : ((V.card : ℕ) : ZMod q) = (t : ZMod q) :=
        (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by rw [hVt, ht, Nat.mod_mod])
      have hV2 := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hV
      rw [ZMod.natCast_zmod_val] at hV2
      linear_combination hid - hV1 + 2 * hV2 +
        ((r₀ : ZMod q) + t + (supp y).card - n) * h2
    · rw [ite_eq_right hVt, zero_mul]
  -- the pairs `(y, u)` with `u △ Yᶜ` in the set where the top sum is not divisible by `m`
  set L : BVec n → ℤ := fun x => ∑ j, a j * (if modGate1 2 (w j) (B j) x then (1 : ℤ) else 0)
    with hLdef
  set E : ℝ := Real.exp (-(n / (10 ^ 4 * (c : ℝ) ^ 2))) with hEdef
  have hsub : (univ.filter fun yu : BVec n × BVec n => ¬ (m : ℤ) ∣ L (xr yu.2 yu.1)) ⊆
      Rr.biUnion fun r => univ.filter fun yu : BVec n × BVec n =>
        ¬ Generic (𝒥 r) (lab r) (supp yu.1) (supp yu.2) := by
    intro yu hyu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hyu
    obtain ⟨r, hr, hne⟩ := hcov yu.2 yu.1 hyu
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨r, hr, fun hg => hne (hgen r hr yu.1 _ hg)⟩
  have hpair : ∀ r ∈ Rr, ((univ.filter fun yu : BVec n × BVec n =>
      ¬ Generic (𝒥 r) (lab r) (supp yu.1) (supp yu.2)).card : ℝ) ≤
        6 * (c : ℝ) ^ 2 * E * 4 ^ n := by
    intro r hr
    have e : (univ.filter fun yu : BVec n × BVec n =>
        ¬ Generic (𝒥 r) (lab r) (supp yu.1) (supp yu.2)).card =
        (univ.filter fun YU : Finset (Fin n) × Finset (Fin n) =>
          ¬ Generic (𝒥 r) (lab r) YU.1 YU.2).card :=
      Finset.card_equiv ((suppEquiv n).prodCongr (suppEquiv n)) fun yu => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rfl
    rw [e]
    have h1 := card_not_generic n c (by omega) (𝒥 r) (lab r)
    have h2 := rare_bound hc1 ε ((𝒥 r).card : ℝ) hε (Nat.cast_nonneg _) (hJR r hr)
    calc _ ≤ 6 * ((c : ℝ) * (𝒥 r).card) ^ 2 * Real.exp (-(n / (5000 * (c : ℝ) ^ 2))) *
          4 ^ n := h1
      _ = 6 * (((c : ℝ) * (𝒥 r).card) ^ 2 * Real.exp (-(n / (5000 * (c : ℝ) ^ 2)))) *
          4 ^ n := by ring
      _ ≤ 6 * ((c : ℝ) ^ 2 * E) * 4 ^ n := by gcongr
      _ = 6 * (c : ℝ) ^ 2 * E * 4 ^ n := by ring
  have hupper : ((univ.filter fun yu : BVec n × BVec n =>
      ¬ (m : ℤ) ∣ L (xr yu.2 yu.1)).card : ℝ) ≤ (m : ℝ) ^ 2 * (6 * (c : ℝ) ^ 2 * E * 4 ^ n) := by
    calc _ ≤ ∑ r ∈ Rr, ((univ.filter fun yu : BVec n × BVec n =>
            ¬ Generic (𝒥 r) (lab r) (supp yu.1) (supp yu.2)).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ Rr, 6 * (c : ℝ) ^ 2 * E * 4 ^ n := Finset.sum_le_sum hpair
      _ = Rr.card * (6 * (c : ℝ) ^ 2 * E * 4 ^ n) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) ^ 2 * (6 * (c : ℝ) ^ 2 * E * 4 ^ n) := by
          gcongr
          exact_mod_cast hRr
  -- for every `y`, the bijection `u ↦ u △ Yᶜ` carries a residue class of `|x|` into this set
  have hlower : (4 : ℝ) ^ n ≤ ((univ.filter fun yu : BVec n × BVec n =>
      ¬ (m : ℤ) ∣ L (xr yu.2 yu.1)).card : ℝ) * 2 ^ (q - 1) := by
    have h1 := card_bvec_level_ge n q r₁ (by omega) hnq
    have hmaps : Set.MapsTo (fun yx : BVec n × BVec n => (yx.1, xr yx.2 yx.1))
        ((univ : Finset (BVec n)) ×ˢ (univ.filter fun x : BVec n =>
          (supp x).card % q = r₁ % q) : Finset (BVec n × BVec n))
        (univ.filter fun yu : BVec n × BVec n => ¬ (m : ℤ) ∣ L (xr yu.2 yu.1)) := by
      intro yx hyx
      rw [Finset.mem_coe, Finset.mem_product] at hyx
      have hx := (Finset.mem_filter.mp hyx.2).2
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      show ¬ (m : ℤ) ∣ L (xr (xr yx.2 yx.1) yx.1)
      rw [xr_xr]
      exact hr₁ _ hx
    have hinj : Set.InjOn (fun yx : BVec n × BVec n => (yx.1, xr yx.2 yx.1))
        ((univ : Finset (BVec n)) ×ˢ (univ.filter fun x : BVec n =>
          (supp x).card % q = r₁ % q) : Finset (BVec n × BVec n)) := by
      intro yx _ yx' _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      refine Prod.ext h1 ?_
      calc yx.2 = xr (xr yx.2 yx.1) yx.1 := (xr_xr _ _).symm
        _ = xr (xr yx'.2 yx'.1) yx'.1 := by rw [h2, h1]
        _ = yx'.2 := xr_xr _ _
    have h2 := Finset.card_le_card_of_injOn _ hmaps hinj
    have hcardB : Fintype.card (BVec n) = 2 ^ n := by simp [BVec]
    rw [Finset.card_product, Finset.card_univ, hcardB] at h2
    have h3 : 4 ^ n ≤ (univ.filter fun yu : BVec n × BVec n =>
        ¬ (m : ℤ) ∣ L (xr yu.2 yu.1)).card * 2 ^ (q - 1) := by
      calc 4 ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
        _ ≤ 2 ^ n * ((univ.filter fun x : BVec n => (supp x).card % q = r₁ % q).card *
            2 ^ (q - 1)) := Nat.mul_le_mul_left _ h1
        _ = 2 ^ n * (univ.filter fun x : BVec n => (supp x).card % q = r₁ % q).card *
            2 ^ (q - 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ h2
    exact_mod_cast h3
  -- contradiction
  refine exp_contra hc1 K ?_ (lt_of_ceil_add_one_le hnlog)
  have h4n : (0 : ℝ) < 4 ^ n := by positivity
  have := hlower.trans (mul_le_mul_of_nonneg_right hupper (by positivity))
  rw [hKdef, ← hEdef]
  nlinarith

end MoParity

end EpRigidity
