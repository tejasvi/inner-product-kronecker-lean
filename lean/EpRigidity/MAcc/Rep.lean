import EpRigidity.MAcc.Statements
import EpRigidity.Proofs.M.OSL

/-!
# The repetition argument for Theorem 3.3 (Remark 3.4)

Let `q = q₁ q₂` with `gcd(m, q₂) = 1`. For `x ∈ {0,1}^{n'}` let `rep x ∈ {0,1}^k` repeat every
coordinate `q₁` times, append `t` ones and then zeros (`q₁ n' + t ≤ k`). Then

* `⟨rep x, rep y⟩ = q₁ ⟨x, y⟩` for `t = 0` (`ip_rep`), so `IP_q(rep x, rep y) = IP_{q₂}(x, y)`;
* `⟨u, rep x⟩ = ⟨u', x⟩ + ∑_{s < t} u_{q₁ n' + s}` with `u'_i = ∑_{s < q₁} u_{q₁ i + s}`
  (`lin_rep`), so a `SYM_w` gate becomes a `SYM_{q₁ w}` gate (`repGate`).

With `n' = ⌊k/q₁⌋`, Theorem 3.3 for `q₂` and weight bound `q₁ w` gives `M_rem_rep`. When `q` has a
prime factor `p ∤ m`, taking `q₂ = p` gives the exponential form `M_rem_rep_exp`. The helpers with
`t > 0` are used for Theorem 3.40 in `MAcc/RepMo.lean`.
-/

open Finset

namespace EpRigidity

namespace MAcc

/-! ## Sums over blocks of consecutive indices -/

theorem macc_sum_range_mul {M : Type*} [AddCommMonoid M] (q₁ : ℕ) (F : ℕ → M) :
    ∀ n : ℕ, ∑ j ∈ range (q₁ * n), F j = ∑ i ∈ range n, ∑ s ∈ range q₁, F (q₁ * i + s)
  | 0 => by simp
  | n + 1 => by
    rw [mul_add, mul_one, Finset.sum_range_add, macc_sum_range_mul q₁ F n, Finset.sum_range_succ]

theorem macc_sum_split {M : Type*} [AddCommMonoid M] (q₁ n' t e : ℕ) (G : ℕ → M) :
    ∑ j ∈ range (q₁ * n' + t + e), G j =
      ∑ i ∈ range n', ∑ s ∈ range q₁, G (q₁ * i + s) + ∑ s ∈ range t, G (q₁ * n' + s) +
        ∑ s ∈ range e, G (q₁ * n' + t + s) := by
  rw [Finset.sum_range_add, Finset.sum_range_add, macc_sum_range_mul]

/-! ## Repetition of coordinates -/

theorem fin2_zero_val : ((0 : Fin 2) : ℕ) = 0 := rfl

theorem fin2_one_val : ((1 : Fin 2) : ℕ) = 1 := rfl

/-- `x` extended by zeros to all of `ℕ`. -/
def ext0 {n : ℕ} (x : BVec n) (i : ℕ) : Fin 2 := if h : i < n then x ⟨i, h⟩ else 0

/-- Coordinate `j` of the vector obtained from `x ∈ {0,1}^{n'}` by repeating every coordinate `q₁`
times, appending `t` ones, and then zeros. -/
def repN (q₁ t n' : ℕ) (x : BVec n') (j : ℕ) : Fin 2 :=
  if j < q₁ * n' then ext0 x (j / q₁) else if j < q₁ * n' + t then 1 else 0

/-- The repeated vector in `{0,1}^k`. -/
def rep (q₁ t n' k : ℕ) (x : BVec n') : BVec k := fun j => repN q₁ t n' x j.val

theorem ext0_fin {n : ℕ} (x : BVec n) (i : Fin n) : ext0 x i.val = x i := by
  unfold ext0
  rw [dite_eq_left i.isLt]

theorem repN_lo {q₁ t n' : ℕ} (hq : 0 < q₁) (x : BVec n') {i s : ℕ} (hi : i < n')
    (hs : s < q₁) : repN q₁ t n' x (q₁ * i + s) = ext0 x i := by
  have h0 : q₁ * (i + 1) ≤ q₁ * n' := Nat.mul_le_mul_left q₁ (Nat.succ_le_of_lt hi)
  have h1 : q₁ * i + s < q₁ * n' := by
    rw [mul_add, mul_one] at h0
    omega
  have h2 : (q₁ * i + s) / q₁ = i := by rw [Nat.mul_add_div hq, Nat.div_eq_of_lt hs, add_zero]
  unfold repN
  rw [ite_eq_left h1, h2]

theorem repN_mid {q₁ t n' : ℕ} (x : BVec n') {s : ℕ} (hs : s < t) :
    repN q₁ t n' x (q₁ * n' + s) = 1 := by
  have h1 : ¬ (q₁ * n' + s < q₁ * n') := by omega
  have h2 : q₁ * n' + s < q₁ * n' + t := by omega
  unfold repN
  rw [ite_eq_right h1, ite_eq_left h2]

theorem repN_hi {q₁ t n' : ℕ} (x : BVec n') (s : ℕ) :
    repN q₁ t n' x (q₁ * n' + t + s) = 0 := by
  have h1 : ¬ (q₁ * n' + t + s < q₁ * n') := by omega
  have h2 : ¬ (q₁ * n' + t + s < q₁ * n' + t) := by omega
  unfold repN
  rw [ite_eq_right h1, ite_eq_right h2]

/-- Sums against one repeated vector. -/
theorem sum_repN {M : Type*} [AddCommMonoid M] {q₁ t n' k : ℕ} (hq : 0 < q₁)
    (hk : q₁ * n' + t ≤ k) (x : BVec n') (F : ℕ → Fin 2 → M) (hF : ∀ j, F j 0 = 0) :
    ∑ j ∈ range k, F j (repN q₁ t n' x j) =
      ∑ i ∈ range n', ∑ s ∈ range q₁, F (q₁ * i + s) (ext0 x i) +
        ∑ s ∈ range t, F (q₁ * n' + s) 1 := by
  obtain ⟨e, rfl⟩ : ∃ e, k = q₁ * n' + t + e := ⟨k - (q₁ * n' + t), by omega⟩
  rw [macc_sum_split]
  have h3 : ∑ s ∈ range e, F (q₁ * n' + t + s) (repN q₁ t n' x (q₁ * n' + t + s)) = 0 :=
    Finset.sum_eq_zero fun s _ => by rw [repN_hi, hF]
  have h2 : ∑ s ∈ range t, F (q₁ * n' + s) (repN q₁ t n' x (q₁ * n' + s)) =
      ∑ s ∈ range t, F (q₁ * n' + s) 1 :=
    Finset.sum_congr rfl fun s hs => by rw [repN_mid x (Finset.mem_range.mp hs)]
  have h1 : ∑ i ∈ range n', ∑ s ∈ range q₁, F (q₁ * i + s) (repN q₁ t n' x (q₁ * i + s)) =
      ∑ i ∈ range n', ∑ s ∈ range q₁, F (q₁ * i + s) (ext0 x i) :=
    Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun s hs => by
      rw [repN_lo hq x (Finset.mem_range.mp hi) (Finset.mem_range.mp hs)]
  rw [h1, h2, h3, add_zero]

/-- Sums against two repeated vectors. -/
theorem sum_repN₂ {M : Type*} [AddCommMonoid M] {q₁ t n' k : ℕ} (hq : 0 < q₁)
    (hk : q₁ * n' + t ≤ k) (x y : BVec n') (F : Fin 2 → Fin 2 → M) (hF : ∀ b, F 0 b = 0) :
    ∑ j ∈ range k, F (repN q₁ t n' x j) (repN q₁ t n' y j) =
      ∑ i ∈ range n', ∑ _s ∈ range q₁, F (ext0 x i) (ext0 y i) + ∑ _s ∈ range t, F 1 1 := by
  obtain ⟨e, rfl⟩ : ∃ e, k = q₁ * n' + t + e := ⟨k - (q₁ * n' + t), by omega⟩
  rw [macc_sum_split]
  have h3 : ∑ s ∈ range e, F (repN q₁ t n' x (q₁ * n' + t + s))
      (repN q₁ t n' y (q₁ * n' + t + s)) = 0 :=
    Finset.sum_eq_zero fun s _ => by rw [repN_hi, hF]
  have h2 : ∑ s ∈ range t, F (repN q₁ t n' x (q₁ * n' + s)) (repN q₁ t n' y (q₁ * n' + s)) =
      ∑ _s ∈ range t, F 1 1 :=
    Finset.sum_congr rfl fun s hs => by
      rw [repN_mid x (Finset.mem_range.mp hs), repN_mid y (Finset.mem_range.mp hs)]
  have h1 : ∑ i ∈ range n', ∑ s ∈ range q₁, F (repN q₁ t n' x (q₁ * i + s))
      (repN q₁ t n' y (q₁ * i + s)) = ∑ i ∈ range n', ∑ _s ∈ range q₁, F (ext0 x i) (ext0 y i) :=
    Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun s hs => by
      rw [repN_lo hq x (Finset.mem_range.mp hi) (Finset.mem_range.mp hs),
        repN_lo hq y (Finset.mem_range.mp hi) (Finset.mem_range.mp hs)]
  rw [h1, h2, h3, add_zero]

theorem sum_fin_rep {M : Type*} [AddCommMonoid M] (q₁ t n' k : ℕ) (x : BVec n')
    (F : ℕ → Fin 2 → M) :
    ∑ j : Fin k, F j.val (rep q₁ t n' k x j) = ∑ j ∈ range k, F j (repN q₁ t n' x j) :=
  Fin.sum_univ_eq_sum_range (fun j => F j (repN q₁ t n' x j)) k

theorem sum_fin_rep₂ {M : Type*} [AddCommMonoid M] (q₁ t n' k : ℕ) (x y : BVec n')
    (F : Fin 2 → Fin 2 → M) :
    ∑ j : Fin k, F (rep q₁ t n' k x j) (rep q₁ t n' k y j) =
      ∑ j ∈ range k, F (repN q₁ t n' x j) (repN q₁ t n' y j) :=
  Fin.sum_univ_eq_sum_range (fun j => F (repN q₁ t n' x j) (repN q₁ t n' y j)) k

/-- `⟨rep x, rep y⟩ = q₁ ⟨x, y⟩` (no fixed ones). -/
theorem ip_rep {q₁ n' k : ℕ} (hq : 0 < q₁) (hk : q₁ * n' ≤ k) (x y : BVec n') :
    ip (rep q₁ 0 n' k x) (rep q₁ 0 n' k y) = q₁ * ip x y := by
  have hk' : q₁ * n' + 0 ≤ k := by omega
  unfold ip
  rw [sum_fin_rep₂ q₁ 0 n' k x y (fun a b => (a : ℕ) * (b : ℕ)),
    sum_repN₂ hq hk' x y (fun a b => (a : ℕ) * (b : ℕ)) (fun b => by simp)]
  simp only [Finset.range_zero, add_zero, Finset.sum_const, Finset.card_range, smul_eq_mul,
    Finset.card_empty, zero_mul]
  rw [← Finset.mul_sum,
    ← Fin.sum_univ_eq_sum_range (fun i => (ext0 x i : ℕ) * (ext0 y i : ℕ)) n']
  simp only [ext0_fin]

/-- Weights extended by zeros. -/
def wext {k : ℕ} (u : Fin k → ℤ) (j : ℕ) : ℤ := if h : j < k then u ⟨j, h⟩ else 0

/-- The weights after repetition: `u'_i = ∑_{s < q₁} u_{q₁ i + s}`. -/
def repW (q₁ n' : ℕ) {k : ℕ} (u : Fin k → ℤ) : Fin n' → ℤ :=
  fun i => ∑ s ∈ range q₁, wext u (q₁ * i.val + s)

/-- `⟨u, rep x⟩ = ⟨u', x⟩ + ∑_{s < t} u_{q₁ n' + s}`. -/
theorem lin_rep {q₁ t n' k : ℕ} (hq : 0 < q₁) (hk : q₁ * n' + t ≤ k) (u : Fin k → ℤ)
    (x : BVec n') :
    ∑ j : Fin k, u j * ((rep q₁ t n' k x j : ℕ) : ℤ) =
      ∑ i : Fin n', repW q₁ n' u i * ((x i : ℕ) : ℤ) + ∑ s ∈ range t, wext u (q₁ * n' + s) := by
  have e1 : ∀ j : Fin k, u j * ((rep q₁ t n' k x j : ℕ) : ℤ) =
      (fun (j : ℕ) (b : Fin 2) => wext u j * ((b : ℕ) : ℤ)) j.val (rep q₁ t n' k x j) := by
    intro j
    simp only [wext, dite_eq_left j.isLt, Fin.eta]
  rw [Finset.sum_congr rfl (fun j _ => e1 j),
    sum_fin_rep q₁ t n' k x (fun (j : ℕ) (b : Fin 2) => wext u j * ((b : ℕ) : ℤ)),
    sum_repN hq hk x (fun (j : ℕ) (b : Fin 2) => wext u j * ((b : ℕ) : ℤ))
      (fun j => by simp)]
  simp only [fin2_one_val, Nat.cast_one, mul_one]
  congr 1
  simp only [← Finset.sum_mul]
  rw [← Fin.sum_univ_eq_sum_range
    (fun i => (∑ s ∈ range q₁, wext u (q₁ * i + s)) * ((ext0 x i : ℕ) : ℤ)) n']
  simp only [repW, ext0_fin]

theorem repW_abs_le {q₁ n' k w : ℕ} (u : Fin k → ℤ) (hu : ∀ i, |u i| ≤ w) (i : Fin n') :
    |repW q₁ n' u i| ≤ ((q₁ * w : ℕ) : ℤ) := by
  unfold repW
  calc |∑ s ∈ range q₁, wext u (q₁ * i.val + s)|
      ≤ ∑ s ∈ range q₁, |wext u (q₁ * i.val + s)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s ∈ range q₁, (w : ℤ) := Finset.sum_le_sum fun s _ => by
        unfold wext
        split_ifs with h
        · exact hu _
        · simp
    _ = ((q₁ * w : ℕ) : ℤ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul]

/-- A `SYM_w` gate on `{0,1}^k` read through the repetition map is a `SYM_{q₁ w}` gate on
`{0,1}^{n'}`. -/
def repGate (q₁ n' : ℕ) {k w : ℕ} (g : SymGate k w) : SymGate n' (q₁ * w) where
  u := repW q₁ n' g.u
  v := repW q₁ n' g.v
  G := g.G
  hu := repW_abs_le g.u g.hu
  hv := repW_abs_le g.v g.hv

theorem repGate_fires {q₁ n' k w : ℕ} (hq : 0 < q₁) (hk : q₁ * n' ≤ k) (g : SymGate k w)
    (x y : BVec n') :
    (repGate q₁ n' g).fires x y ↔ g.fires (rep q₁ 0 n' k x) (rep q₁ 0 n' k y) := by
  have hk' : q₁ * n' + 0 ≤ k := by omega
  have h : linZ g.u g.v (rep q₁ 0 n' k x) (rep q₁ 0 n' k y) =
      linZ (repW q₁ n' g.u) (repW q₁ n' g.v) x y := by
    unfold linZ
    rw [lin_rep hq hk' g.u x, lin_rep hq hk' g.v y]
    simp only [Finset.range_zero, Finset.sum_empty, add_zero]
  unfold SymGate.fires
  change g.G (linZ (repW q₁ n' g.u) (repW q₁ n' g.v) x y) = true ↔
    g.G (linZ g.u g.v (rep q₁ 0 n' k x) (rep q₁ 0 n' k y)) = true
  rw [h]

theorem IPq_rep {q₁ q₂ n' k : ℕ} (hq : 0 < q₁) (hk : q₁ * n' ≤ k) (x y : BVec n') :
    IPq (q₁ * q₂) (rep q₁ 0 n' k x) (rep q₁ 0 n' k y) ↔ IPq q₂ x y := by
  unfold IPq
  rw [ip_rep hq hk, Nat.mul_mod_mul_left, Nat.mul_eq_zero]
  constructor
  · rintro (h | h)
    · omega
    · exact h
  · exact fun h => Or.inr h

/-! ## The repetition argument -/

theorem M_rem_rep_holds : M_rem_rep := by
  intro q₁ q₂ m w hq₁ hq₂ hm hcop hw
  have hw' : 1 ≤ q₁ * w := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  obtain ⟨k₁, hk₁⟩ := M_thm_holds q₂ m (q₁ * w) hq₂ hm hcop hw'
  refine ⟨k₁, fun k s hk hcomp => ?_⟩
  obtain ⟨a, A, g, hA, hf⟩ := hcomp
  have hq : 0 < q₁ := hq₁
  have hkk : q₁ * (k / q₁) ≤ k := Nat.mul_div_le k q₁
  have hk' : k₁ ≤ k / q₁ := (Nat.le_div_iff_mul_le hq).mpr (by rw [mul_comm]; exact hk)
  have hcomp' : ModSymComputesIPq q₂ m (q₁ * w) (k / q₁) s := by
    refine ⟨a, A, fun j => repGate q₁ (k / q₁) (g j), hA, ?_⟩
    rcases hf with hf | hf
    · left
      intro x y
      have := hf (rep q₁ 0 (k / q₁) k x) (rep q₁ 0 (k / q₁) k y)
      rw [IPq_rep hq hkk] at this
      simpa only [repGate_fires hq hkk] using this
    · right
      intro x y
      have := hf (rep q₁ 0 (k / q₁) k x) (rep q₁ 0 (k / q₁) k y)
      rw [IPq_rep hq hkk] at this
      simpa only [repGate_fires hq hkk] using this
  exact hk₁ (k / q₁) s hk' hcomp'

theorem macc_epsM_pos {c q : ℕ} (hc : 1 ≤ c) (hq : 1 ≤ q) : 0 < epsM c q := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  unfold epsM C0
  exact div_pos one_pos (mul_pos (mul_pos (by norm_num) (pow_pos hcR 8)) hqR)

theorem M_rem_rep_exp_holds : M_rem_rep_exp := by
  rintro q m w hq hm hw ⟨p, hp, hpq, hpm⟩
  obtain ⟨q₁, rfl⟩ : ∃ q₁, q = q₁ * p := ⟨q / p, (Nat.div_mul_cancel hpq).symm⟩
  have hq₁ : 1 ≤ q₁ := by
    rcases Nat.eq_zero_or_pos q₁ with h | h
    · rw [h, zero_mul] at hq
      omega
    · exact h
  have hcop : Nat.Coprime m p := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm)
  obtain ⟨k₁, hk₁⟩ := M_rem_rep_holds q₁ p m w hq₁ hp.two_le hm hcop hw
  have hD : 1 ≤ Dm m := ThmM.Dm_pos m hm
  obtain ⟨ε₂, hε₂⟩ : ∃ e : ℝ, e = epsM ((2 * (q₁ * w) + 1) ^ Dm m) p := ⟨_, rfl⟩
  have hε₂pos : 0 < ε₂ := by
    rw [hε₂]
    exact macc_epsM_pos (Nat.one_le_pow _ _ (by omega)) (by have := hp.two_le; omega)
  have hq₁R : (0 : ℝ) < q₁ := by exact_mod_cast hq₁
  have hDR : (0 : ℝ) < Dm m := by exact_mod_cast hD
  have hq₁ne : (q₁ : ℝ) ≠ 0 := hq₁R.ne'
  have hDne : (Dm m : ℝ) ≠ 0 := hDR.ne'
  have hεpos : 0 < ε₂ / (2 * (q₁ : ℝ) * (Dm m : ℝ)) :=
    div_pos hε₂pos (mul_pos (mul_pos (by norm_num) hq₁R) hDR)
  refine ⟨ε₂ / (2 * (q₁ : ℝ) * (Dm m : ℝ)), hεpos, max (q₁ * k₁) (2 * q₁),
    fun k s hk hcomp => ?_⟩
  rw [max_le_iff] at hk
  have h1 := hk₁ k s hk.1 hcomp
  rw [← hε₂] at h1
  refine le_trans (Real.exp_le_exp.mpr ?_) h1
  have h2 : k ≤ 2 * (q₁ * (k / q₁)) := by
    have e1 := Nat.div_add_mod k q₁
    have e2 := Nat.mod_lt k (show q₁ > 0 by omega)
    have e3 := hk.2
    generalize q₁ * (k / q₁) = P at e1 ⊢
    generalize k % q₁ = r at e1 e2
    omega
  have hfl : (k : ℝ) ≤ 2 * (q₁ : ℝ) * ((k / q₁ : ℕ) : ℝ) := by
    have : ((k : ℕ) : ℝ) ≤ ((2 * (q₁ * (k / q₁)) : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at this
    linarith
  calc ε₂ / (2 * (q₁ : ℝ) * (Dm m : ℝ)) * k
      ≤ ε₂ / (2 * (q₁ : ℝ) * (Dm m : ℝ)) * (2 * (q₁ : ℝ) * ((k / q₁ : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hfl hεpos.le
    _ = ε₂ * ((k / q₁ : ℕ) : ℝ) / (Dm m : ℝ) := by
        field_simp

end MAcc

end EpRigidity
