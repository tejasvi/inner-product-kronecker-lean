import EpRigidity.F82.R1.Amplify2

/-!
# One-sided amplification over `ℤ_n^h` (proof of Theorem 7.5)

Section 7, proof of Theorem 7.5: "On `𝔅` we run the amplification of that proof over `G = ℤ_{ℓ^a}^h` ... Since
`T ≤ f_{ℓ^a}` on `𝔅`, a copy marks a wrong value only where `C̃` errs. ... This is the case `Y = f_r` of that
proof, except that each wrong value is bounded by the total error of `C̃` on `𝔅` rather than by
`(ν+ε)/(r−1)`; so the primality of `r`, which that bound uses, is not needed here, and the scaling `λ_c` may be
taken to be `1`."

`amplify1s`: for any `n ≥ 1` and a `0/1` matrix `C` on `ℤ_n^h × ℤ_n^h` with at most `R` rank-one terms, if the
true-value rate `cntV C 0 / N²` exceeds the rate `cntN C / N²` of all entries with `C = 1` and `⟨z, w⟩ ≠ 0` by at
least `δ > 0`, then `T` copies with `2^{16} n ≤ T δ²` give a matrix `F` with at most `n 2^T (R n + 1)^T`
rank-one terms that differs from `(ω^{⟨x,y⟩})` in at most `N²/2^{16}` entries, `N = n^h`.  Each copy uses the
coins `α, β` and marks `v` where `C(x + α, y + β) = 1` and `⟨x, y⟩ - ⟨x + α, y + β⟩ = v`; the rate of a wrong value
`v` is `cntV C (⟨x,y⟩ - v) / N² ≤ cntN C / N²` (`mark1_count`, `cntV_le_cntN`).
-/

namespace EpRigidity.R1

open Finset

/-- The coins of one copy: `α, β ∈ ℤ_n^h`. -/
abbrev Coin1 (n h : ℕ) := Vec n h × Vec n h

/-- The `x`-part `-⟨x, β⟩` of `v_c`. -/
def vca1 {n h : ℕ} (κ : Coin1 n h) (x : Vec n h) : ZMod n := -ipZ x κ.2

/-- The `y`-part `-(⟨α, y⟩ + ⟨α, β⟩)` of `v_c`. -/
def vcb1 {n h : ℕ} (κ : Coin1 n h) (y : Vec n h) : ZMod n := -(ipZ κ.1 y + ipZ κ.1 κ.2)

theorem ipZ_add {n h : ℕ} (x α y β : Vec n h) :
    ipZ (x + α) (y + β) = ipZ x y + ipZ x β + ipZ α y + ipZ α β := by
  simp only [ipZ, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem vc1_eq {n h : ℕ} (κ : Coin1 n h) (x y : Vec n h) :
    vca1 κ x + vcb1 κ y = ipZ x y - ipZ (x + κ.1) (y + κ.2) := by
  unfold vca1 vcb1
  rw [ipZ_add]
  ring

/-- The mark `C(x + α, y + β) [v_c = v]` of one copy with coins `κ = (α, β)`. -/
def mark1 {n h : ℕ} {K : Type} [Field K] (C : Matrix (Vec n h) (Vec n h) K) (v : ZMod n)
    (κ : Coin1 n h) (x y : Vec n h) : K :=
  C (x + κ.1) (y + κ.2) * (if vca1 κ x + vcb1 κ y = v then 1 else 0)

theorem mark1_eq_one_iff {n h : ℕ} {K : Type} [Field K] {C : Matrix (Vec n h) (Vec n h) K}
    (hC : ∀ z w, C z w = 0 ∨ C z w = 1) (v : ZMod n) (κ : Coin1 n h) (x y : Vec n h) :
    mark1 C v κ x y = 1 ↔ C (x + κ.1) (y + κ.2) = 1 ∧ vca1 κ x + vcb1 κ y = v := by
  rcases hC (x + κ.1) (y + κ.2) with h0 | h0 <;> by_cases hv : vca1 κ x + vcb1 κ y = v <;>
    simp [mark1, h0, hv]

theorem mark1_zero_or_one {n h : ℕ} {K : Type} [Field K] {C : Matrix (Vec n h) (Vec n h) K}
    (hC : ∀ z w, C z w = 0 ∨ C z w = 1) (v : ZMod n) (κ : Coin1 n h) (x y : Vec n h) :
    mark1 C v κ x y = 0 ∨ mark1 C v κ x y = 1 := by
  rcases hC (x + κ.1) (y + κ.2) with h0 | h0 <;> by_cases hv : vca1 κ x + vcb1 κ y = v <;>
    simp [mark1, h0, hv]

variable {n : ℕ} [NeZero n]

/-- The marks of one copy for one value have at most `R n` rank-one terms. -/
theorem isLowRank_mark1 {h : ℕ} {K : Type} [Field K] {C : Matrix (Vec n h) (Vec n h) K} {R : ℕ}
    (hR : IsLowRank R C) (v : ZMod n) (κ : Coin1 n h) :
    IsLowRank (R * n) (fun x y => mark1 C v κ x y) :=
  (hR.comp (fun x => x + κ.1) (fun y => y + κ.2)).hadamard
    (isLowRank_indicator_add (vca1 κ) (vcb1 κ) v)

/-- `#{(z, w) : C z w = 1, ⟨z, w⟩ = t}`. -/
def cntV {h : ℕ} {K : Type} [Field K] [DecidableEq K] (C : Matrix (Vec n h) (Vec n h) K)
    (t : ZMod n) : ℝ :=
  ∑ z : Vec n h, ∑ w : Vec n h, if C z w = 1 ∧ ipZ z w = t then 1 else 0

/-- `#{(z, w) : C z w = 1, ⟨z, w⟩ ≠ 0}`. -/
def cntN {h : ℕ} {K : Type} [Field K] [DecidableEq K] (C : Matrix (Vec n h) (Vec n h) K) : ℝ :=
  ∑ z : Vec n h, ∑ w : Vec n h, if C z w = 1 ∧ ipZ z w ≠ 0 then 1 else 0

theorem cntV_le_cntN {h : ℕ} {K : Type} [Field K] [DecidableEq K] (C : Matrix (Vec n h) (Vec n h) K)
    {t : ZMod n} (ht : t ≠ 0) : cntV C t ≤ cntN C := by
  unfold cntV cntN
  refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun w _ => ?_
  by_cases h1 : C z w = 1 ∧ ipZ z w = t
  · have h2 : C z w = 1 ∧ ipZ z w ≠ 0 := ⟨h1.1, by rw [h1.2]; exact ht⟩
    rw [ite_eq_left h1, ite_eq_left h2]
  · rw [ite_eq_right h1]
    split_ifs <;> norm_num

/-- **Marking rates.**  The number of coin values for which the copy marks `v` at `(x, y)` is
`cntV C (⟨x, y⟩ - v)`, out of `N²`. -/
theorem mark1_count {h : ℕ} {K : Type} [Field K] [DecidableEq K] {C : Matrix (Vec n h) (Vec n h) K}
    (hC : ∀ z w, C z w = 0 ∨ C z w = 1) (v : ZMod n) (x y : Vec n h) :
    (∑ κ : Coin1 n h, if mark1 C v κ x y = 1 then (1:ℝ) else 0) = cntV C (ipZ x y - v) := by
  have step1 : ∀ κ : Coin1 n h, (if mark1 C v κ x y = 1 then (1:ℝ) else 0) =
      if C (x + κ.1) (y + κ.2) = 1 ∧ ipZ (x + κ.1) (y + κ.2) = ipZ x y - v then 1 else 0 := by
    intro κ
    have hiff : mark1 C v κ x y = 1 ↔
        (C (x + κ.1) (y + κ.2) = 1 ∧ ipZ (x + κ.1) (y + κ.2) = ipZ x y - v) := by
      rw [mark1_eq_one_iff hC, vc1_eq]
      exact and_congr_right fun _ => ⟨fun h2 => by rw [← h2]; ring, fun h2 => by rw [h2]; ring⟩
    by_cases hm : mark1 C v κ x y = 1
    · rw [ite_eq_left hm, ite_eq_left (hiff.mp hm)]
    · rw [ite_eq_right hm, ite_eq_right (fun hm' => hm (hiff.mpr hm'))]
  rw [Finset.sum_congr rfl fun κ _ => step1 κ, Fintype.sum_prod_type]
  unfold cntV
  refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun α => ?_
  refine Fintype.sum_equiv (Equiv.addLeft y) _ _ fun β => ?_
  rfl

/-- **One-sided amplification over `ℤ_n^h`.** -/
theorem amplify1s {h : ℕ} {K : Type} [Field K] [DecidableEq K] (ωK : K)
    (C : Matrix (Vec n h) (Vec n h) K) (hC : ∀ z w, C z w = 0 ∨ C z w = 1)
    {R : ℕ} (hR : IsLowRank R C) (δ : ℝ) (hδ : 0 < δ)
    (hgap : δ ≤ cntV C 0 / ((n:ℝ) ^ h) ^ 2 - cntN C / ((n:ℝ) ^ h) ^ 2)
    (T : ℕ) (hT : (2:ℝ) ^ 16 * n ≤ T * δ ^ 2) :
    ∃ F : Matrix (Vec n h) (Vec n h) K, IsLowRank (n * (2 ^ T * (R * n + 1) ^ T)) F ∧
      ((univ.filter fun q : Vec n h × Vec n h => F q.1 q.2 ≠ ωK ^ (ipZ q.1 q.2).val).card : ℝ) ≤
        ((n:ℝ) ^ h) ^ 2 / 2 ^ 16 := by
  classical
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hNpos : (0:ℝ) < (n:ℝ) ^ h := pow_pos (by linarith) h
  have hN2pos : (0:ℝ) < ((n:ℝ) ^ h) ^ 2 := by positivity
  have hT0 : (0:ℝ) ≤ T := Nat.cast_nonneg T
  have hTpos : (0:ℝ) < T := by
    rcases hT0.lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      rw [← heq, zero_mul] at hT
      have : (0:ℝ) < (2:ℝ) ^ 16 * n := mul_pos (by norm_num) (by linarith)
      linarith
  have htpos : (0:ℝ) < T * δ / 2 := div_pos (mul_pos hTpos hδ) two_pos
  have hcardV : (Fintype.card (Vec n h) : ℝ) = (n:ℝ) ^ h := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]
  have hcardΩ : (Fintype.card (Coin1 n h) : ℝ) = ((n:ℝ) ^ h) ^ 2 := by
    rw [Fintype.card_prod, Nat.cast_mul, hcardV]
    ring
  have hMpos : (0:ℝ) ≤ (Fintype.card (Coin1 n h) : ℝ) ^ T := by positivity
  obtain ⟨qA, hqA⟩ : ∃ q : ℝ, q = cntV C 0 / ((n:ℝ) ^ h) ^ 2 := ⟨_, rfl⟩
  obtain ⟨qB, hqB⟩ : ∃ q : ℝ, q = cntN C / ((n:ℝ) ^ h) ^ 2 := ⟨_, rfl⟩
  rw [← hqA, ← hqB] at hgap
  -- the marks as real `0/1` functions of the coins, and their means
  obtain ⟨φ, hφ⟩ : ∃ φ : Vec n h → Vec n h → ZMod n → Coin1 n h → ℝ,
      φ = fun x y v κ => if mark1 C v κ x y = 1 then 1 else 0 := ⟨_, rfl⟩
  have hφ01 : ∀ x y v κ, φ x y v κ = 0 ∨ φ x y v κ = 1 := by
    intro x y v κ
    rw [hφ]
    by_cases hm : mark1 C v κ x y = 1
    · right
      exact ite_eq_left hm
    · left
      exact ite_eq_right hm
  have hmean : ∀ x y v, (∑ κ, φ x y v κ) / Fintype.card (Coin1 n h) =
      cntV C (ipZ x y - v) / ((n:ℝ) ^ h) ^ 2 := by
    intro x y v
    have hsum : (∑ κ, φ x y v κ) = cntV C (ipZ x y - v) := by
      rw [hφ]
      exact mark1_count hC v x y
    rw [hsum, hcardΩ]
  -- the second-moment bound for each entry and value
  have hcheb : ∀ x y v, ((univ.filter fun ω : Fin T → Coin1 n h =>
      T * δ / 2 ≤ |∑ c, φ x y v (ω c) - T * (cntV C (ipZ x y - v) / ((n:ℝ) ^ h) ^ 2)|).card : ℝ) *
        (T * δ / 2) ^ 2 ≤ T * (Fintype.card (Coin1 n h) : ℝ) ^ T / 4 := by
    intro x y v
    have hc := chebyshev_count (Ω₀ := Coin1 n h) (T := T) (φ x y v) (hφ01 x y v) (T * δ / 2) htpos
    rw [hmean x y v] at hc
    exact hc
  -- the bad copies for an entry
  obtain ⟨Bad, hBad⟩ : ∃ Bad : Vec n h → Vec n h → (Fin T → Coin1 n h) → Prop,
      Bad = fun x y ω => ∃ v : ZMod n,
        T * δ / 2 ≤ |∑ c, φ x y v (ω c) - T * (cntV C (ipZ x y - v) / ((n:ℝ) ^ h) ^ 2)| := ⟨_, rfl⟩
  have hbad_card : ∀ x y, ((univ.filter (Bad x y)).card : ℝ) ≤
      (Fintype.card (Coin1 n h) : ℝ) ^ T / 2 ^ 16 := by
    intro x y
    have hsub : univ.filter (Bad x y) ⊆ univ.biUnion (fun v : ZMod n =>
        univ.filter fun ω : Fin T → Coin1 n h =>
          T * δ / 2 ≤ |∑ c, φ x y v (ω c) - T * (cntV C (ipZ x y - v) / ((n:ℝ) ^ h) ^ 2)|) := by
      intro ω hω
      rw [Finset.mem_filter, hBad] at hω
      obtain ⟨v, hv⟩ := hω.2
      exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hv⟩⟩
    have h1 : ((univ.filter (Bad x y)).card : ℝ) ≤ ∑ v : ZMod n,
        ((univ.filter fun ω : Fin T → Coin1 n h =>
          T * δ / 2 ≤ |∑ c, φ x y v (ω c) - T * (cntV C (ipZ x y - v) / ((n:ℝ) ^ h) ^ 2)|).card : ℝ) := by
      have hle := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      exact_mod_cast hle
    have h2 : ∀ v : ZMod n, ((univ.filter fun ω : Fin T → Coin1 n h =>
        T * δ / 2 ≤ |∑ c, φ x y v (ω c) - T * (cntV C (ipZ x y - v) / ((n:ℝ) ^ h) ^ 2)|).card : ℝ) ≤
        (Fintype.card (Coin1 n h) : ℝ) ^ T / (T * δ ^ 2) := by
      intro v
      have hc := hcheb x y v
      rw [le_div_iff₀ (mul_pos hTpos (pow_pos hδ 2))]
      have hsq : (T * δ / 2) ^ 2 = T * (T * δ ^ 2) / 4 := by ring
      rw [hsq] at hc
      nlinarith [hc, hTpos]
    calc ((univ.filter (Bad x y)).card : ℝ)
        ≤ ∑ _v : ZMod n, (Fintype.card (Coin1 n h) : ℝ) ^ T / (T * δ ^ 2) :=
          h1.trans (Finset.sum_le_sum fun v _ => h2 v)
      _ = n * ((Fintype.card (Coin1 n h) : ℝ) ^ T / (T * δ ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      _ ≤ (Fintype.card (Coin1 n h) : ℝ) ^ T / 2 ^ 16 := by
          rw [mul_div_assoc', div_le_div_iff₀ (mul_pos hTpos (pow_pos hδ 2)) (by positivity)]
          nlinarith [hT, hMpos]
  -- averaging over the copies
  have hswap : ∑ q : Vec n h × Vec n h, ((univ.filter (Bad q.1 q.2)).card : ℝ) =
      ∑ ω : Fin T → Coin1 n h,
        ((univ.filter fun q : Vec n h × Vec n h => Bad q.1 q.2 ω).card : ℝ) := by
    simp only [Finset.natCast_card_filter]
    exact Finset.sum_comm
  have hsum_bad : ∑ q : Vec n h × Vec n h, ((univ.filter (Bad q.1 q.2)).card : ℝ) ≤
      ((n:ℝ) ^ h) ^ 2 * ((Fintype.card (Coin1 n h) : ℝ) ^ T / 2 ^ 16) := by
    calc ∑ q : Vec n h × Vec n h, ((univ.filter (Bad q.1 q.2)).card : ℝ)
        ≤ ∑ _q : Vec n h × Vec n h, (Fintype.card (Coin1 n h) : ℝ) ^ T / 2 ^ 16 :=
          Finset.sum_le_sum fun q _ => hbad_card q.1 q.2
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul,
            hcardV]
          ring
  obtain ⟨ω, -, hω⟩ := Finset.exists_le_of_sum_le (s := (univ : Finset (Fin T → Coin1 n h)))
    Finset.univ_nonempty
    (f := fun ω => ((univ.filter fun q : Vec n h × Vec n h => Bad q.1 q.2 ω).card : ℝ))
    (g := fun _ => ((n:ℝ) ^ h) ^ 2 / 2 ^ 16) (by
      rw [← hswap, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      refine hsum_bad.trans (le_of_eq ?_)
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      ring)
  -- the side of the true value: above the threshold
  obtain ⟨S, hS⟩ : ∃ S : ℕ → Prop, S = fun k : ℕ => T * (qA + qB) / 2 < (k : ℝ) := ⟨_, rfl⟩
  have hS_iff : ∀ k : ℕ, S k ↔ T * (qA + qB) / 2 < (k : ℝ) := fun k => by rw [hS]
  refine ⟨fun x y => ∑ v : ZMod n, ωK ^ v.val * ∑ a : Fin T → Bool,
      (if S (univ.filter fun c => a c = true).card then (1:K) else 0) *
        ∏ c, (if a c = true then mark1 C v (ω c) x y else 1 - mark1 C v (ω c) x y), ?_, ?_⟩
  · -- the rank
    have hG : ∀ v : ZMod n, IsLowRank (2 ^ T * (R * n + 1) ^ T) (fun x y => ∑ a : Fin T → Bool,
        (if S (univ.filter fun c => a c = true).card then (1:K) else 0) *
          ∏ c, (if a c = true then mark1 C v (ω c) x y else 1 - mark1 C v (ω c) x y)) :=
      fun v => isLowRank_bits (fun a => if S (univ.filter fun c => a c = true).card then (1:K) else 0)
        (fun c x y => mark1 C v (ω c) x y) (fun c => isLowRank_mark1 hR v (ω c))
    have hsum := IsLowRank.sum (univ : Finset (ZMod n)) (fun _ => 2 ^ T * (R * n + 1) ^ T)
      (fun v x y => ωK ^ v.val * ∑ a : Fin T → Bool,
        (if S (univ.filter fun c => a c = true).card then (1:K) else 0) *
          ∏ c, (if a c = true then mark1 C v (ω c) x y else 1 - mark1 C v (ω c) x y))
      (fun v _ => (hG v).smul (ωK ^ v.val))
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at hsum
    exact hsum
  · -- the wrong entries lie among the entries for which `ω` is bad
    refine le_trans ?_ hω
    refine Nat.cast_le.mpr (Finset.card_le_card ?_)
    rintro ⟨x, y⟩ hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    by_contra hgood
    apply hq
    have hTd : T * δ ≤ T * (qA - qB) := mul_le_mul_of_nonneg_left hgap hT0
    have hside : ∀ v : ZMod n,
        S (univ.filter fun c => mark1 C v (ω c) x y = 1).card ↔ v = ipZ x y := by
      intro v
      have hdev : |∑ c, φ x y v (ω c) - T * (cntV C (ipZ x y - v) / ((n:ℝ) ^ h) ^ 2)| <
          T * δ / 2 :=
        not_le.mp fun hle => hgood (by rw [hBad]; exact ⟨v, hle⟩)
      have hcnt : ((univ.filter fun c => mark1 C v (ω c) x y = 1).card : ℝ) =
          ∑ c, φ x y v (ω c) := by
        rw [Finset.natCast_card_filter, hφ]
      rw [hS_iff, hcnt]
      obtain ⟨hlo, hhi⟩ := abs_lt.mp hdev
      by_cases hv : v = ipZ x y
      · have hm : cntV C (ipZ x y - v) / ((n:ℝ) ^ h) ^ 2 = qA := by
          rw [hv, sub_self, hqA]
        rw [hm] at hlo
        exact ⟨fun _ => hv, fun _ => by linarith⟩
      · have hne : ipZ x y - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
        have hm : cntV C (ipZ x y - v) / ((n:ℝ) ^ h) ^ 2 ≤ qB := by
          rw [hqB]
          exact div_le_div_of_nonneg_right (cntV_le_cntN C hne) hN2pos.le
        have hmT : T * (cntV C (ipZ x y - v) / ((n:ℝ) ^ h) ^ 2) ≤ T * qB :=
          mul_le_mul_of_nonneg_left hm hT0
        refine ⟨fun hcase => ?_, fun hh => absurd hh hv⟩
        exfalso
        linarith
    have hG : ∀ v : ZMod n, (∑ a : Fin T → Bool,
        (if S (univ.filter fun c => a c = true).card then (1:K) else 0) *
          ∏ c, (if a c = true then mark1 C v (ω c) x y else 1 - mark1 C v (ω c) x y)) =
        if S (univ.filter fun c => mark1 C v (ω c) x y = 1).card then 1 else 0 := by
      intro v
      rw [multilinear_expand (fun a => if S (univ.filter fun c => a c = true).card then (1:K) else 0)
        (fun c => mark1 C v (ω c) x y) (fun c => mark1_zero_or_one hC v (ω c) x y)]
      simp only [decide_eq_true_eq]
    simp only [hG]
    rw [Finset.sum_eq_single (ipZ x y)]
    · rw [ite_eq_left ((hside _).mpr rfl), mul_one]
    · intro v _ hv
      rw [ite_eq_right (fun hh => hv ((hside v).mp hh)), mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot

end EpRigidity.R1
