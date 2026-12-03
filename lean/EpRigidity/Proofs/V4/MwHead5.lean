import EpRigidity.Proofs.V4.MwHead4
import EpRigidity.Proofs.V4.MwParams

/-!
# Headed pieces: the one-sided lemma under the parameter conditions

`osl_H`: the one-sided conclusion for a Young sum of headed pieces (heads of at most `k/(4c)`
points) for `(Y, x)` generic in the sense of `GenericH`, under the conditions
* `(cN + (k² + 1)^Δ (N + 1)) · 2e^{−k/(18400c³)} < 1` (the union bound of Lemmas 3.36 and 3.38),
* `Δ ≤ k/(3200c³)` and `q (40c ln(2N) + 1) ≤ 0.037k/c²`,
which hold for `N ≤ e^{ε₃ k}`, `ε₃ = 1/(4·10⁷ (c⁴ ln k + c³ q))`, when `10⁷ c³ q ln k ≤ k`
(`ph2`, `ph3`, `ph4`).
-/

open Finset

namespace EpRigidity

namespace MwHead

open ThmM MwNode MwMatch MwAnchor MwPartA MwPartB MwParams

variable {k c c' : ℕ} {ι : Type*}

/-- `ε₃(c, q, k) = 1/(4·10⁷ (c⁴ ln k + c³ q))`. -/
noncomputable def epsH (c q k : ℕ) : ℝ :=
  1 / (4 * 10 ^ 7 * ((c : ℝ) ^ 4 * Real.log k + (c : ℝ) ^ 3 * q))

/-- `c ε₃ k ≤ k/(4·10⁷ c³ ln k)` and `ε₃ k ≤ k/(4·10⁷ c³ q)`. -/
theorem epsH_bounds {c q k : ℕ} (hc : 2 ≤ c) (hq : 2 ≤ q) (hL : 0 < Real.log k) :
    (c : ℝ) * (epsH c q k * k) ≤ (k : ℝ) / (c : ℝ) ^ 3 / Real.log k / (4 * 10 ^ 7) ∧
      epsH c q k * k ≤ (k : ℝ) / ((c : ℝ) ^ 3 * q) / (4 * 10 ^ 7) := by
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold epsH
  constructor
  · rw [show (c : ℝ) * (1 / (4 * 10 ^ 7 * ((c : ℝ) ^ 4 * Real.log k + (c : ℝ) ^ 3 * q)) * k) =
        (c : ℝ) * k / (4 * 10 ^ 7 * ((c : ℝ) ^ 4 * Real.log k + (c : ℝ) ^ 3 * q)) by ring,
      show (k : ℝ) / (c : ℝ) ^ 3 / Real.log k / (4 * 10 ^ 7) =
        (c : ℝ) * k / (4 * 10 ^ 7 * ((c : ℝ) ^ 4 * Real.log k)) by field_simp]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have : 0 ≤ (c : ℝ) ^ 3 * q := by positivity
    linarith
  · rw [show 1 / (4 * 10 ^ 7 * ((c : ℝ) ^ 4 * Real.log k + (c : ℝ) ^ 3 * q)) * k =
        k / (4 * 10 ^ 7 * ((c : ℝ) ^ 4 * Real.log k + (c : ℝ) ^ 3 * q)) by ring,
      show (k : ℝ) / ((c : ℝ) ^ 3 * q) / (4 * 10 ^ 7) = k / (4 * 10 ^ 7 * ((c : ℝ) ^ 3 * q)) by
        ring]
    apply div_le_div_of_nonneg_left hk0 (by positivity)
    have : 0 ≤ (c : ℝ) ^ 4 * Real.log k := by positivity
    linarith

/-- `Δ ≤ k/(3200c³)` for headed pieces, and `Δ ≤ 1.4·10⁻⁵ X/ln k + 2`. -/
theorem ph3 {c q k N : ℕ} (hc : 2 ≤ c) (hq : 2 ≤ q) (hk : 2 ≤ k)
    (hA : (10 ^ 7 : ℝ) * (c : ℝ) ^ 3 * q * Real.log k ≤ k) (hN : 1 ≤ N)
    (hNe : Real.log N ≤ epsH c q k * k) :
    (DeltaH c N : ℝ) ≤ (k : ℝ) / (c : ℝ) ^ 3 / Real.log k * (14 / 10 ^ 6) + 2 ∧
      (DeltaH c N : ℝ) ≤ k / (3200 * (c : ℝ) ^ 3) := by
  obtain ⟨hL, -, hX2, -⟩ := base_facts hc hq hk hA
  have hL0 : 0 < Real.log k := by linarith
  obtain ⟨he1, -⟩ := epsH_bounds (k := k) hc hq hL0
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hN0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  set X : ℝ := (k : ℝ) / (c : ℝ) ^ 3 with hXdef
  have h1 : Real.log N / rhoH c = 560 * ((c : ℝ) * Real.log N) := by
    unfold rhoH; field_simp
  have h2 : (c : ℝ) * Real.log N ≤ X / Real.log k / (4 * 10 ^ 7) :=
    (mul_le_mul_of_nonneg_left hNe (by positivity)).trans he1
  have h3 := ceil_add_one_le (div_nonneg hN0 (rhoH_pos (by omega)).le : 0 ≤ Real.log N / rhoH c)
  rw [h1] at h3
  have h4 : (DeltaH c N : ℝ) ≤ X / Real.log k * (14 / 10 ^ 6) + 2 := by
    unfold DeltaH
    rw [h1]
    have : 560 * (X / Real.log k / (4 * 10 ^ 7)) = X / Real.log k * (14 / 10 ^ 6) := by ring
    linarith
  refine ⟨h4, ?_⟩
  have h5 : X / Real.log k ≤ X * (100 / 69) := by
    rw [div_le_iff₀ hL0]
    have hX0 : 0 ≤ X := by positivity
    nlinarith
  have e : (k : ℝ) / (3200 * (c : ℝ) ^ 3) = X / 3200 := by rw [hXdef]; ring
  rw [e]
  nlinarith

/-- `q (40c ln(2N) + 1) ≤ 0.037k/c²` for headed pieces. -/
theorem ph4 {c q k N : ℕ} (hc : 2 ≤ c) (hq : 2 ≤ q) (hk : 2 ≤ k)
    (hA : (10 ^ 7 : ℝ) * (c : ℝ) ^ 3 * q * Real.log k ≤ k) (hN : 1 ≤ N)
    (hNe : Real.log N ≤ epsH c q k * k) :
    (q : ℝ) * (40 * c * Real.log (2 * N) + 1) ≤ 37 / 1000 * k / (c : ℝ) ^ 2 := by
  obtain ⟨hL, hX, -, -⟩ := base_facts hc hq hk hA
  have hL0 : 0 < Real.log k := by linarith
  obtain ⟨-, he2⟩ := epsH_bounds (k := k) hc hq hL0
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog2 : Real.log (2 * N) ≤ 7 / 10 + epsH c q k * k := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    have := Real.log_two_lt_d9
    linarith
  have h1 : 40 * (c : ℝ) * q * (epsH c q k * k) ≤ (k : ℝ) / (c : ℝ) ^ 2 / 10 ^ 6 := by
    have := mul_le_mul_of_nonneg_left he2 (by positivity : (0 : ℝ) ≤ 40 * c * q)
    refine this.trans (le_of_eq ?_)
    field_simp
    ring
  have h2 : (k : ℝ) / (c : ℝ) ^ 2 = c * ((k : ℝ) / (c : ℝ) ^ 3) := by field_simp
  have h3 : 10 ^ 7 * (q : ℝ) * (69 / 100) ≤ (k : ℝ) / (c : ℝ) ^ 3 := by nlinarith
  have h4 : (q : ℝ) * (40 * c * Real.log (2 * N) + 1) ≤
      (q : ℝ) * (40 * c * (7 / 10 + epsH c q k * k) + 1) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  rw [show 37 / 1000 * (k : ℝ) / (c : ℝ) ^ 2 = 37 / 1000 * ((k : ℝ) / (c : ℝ) ^ 2) by ring]
  rw [h2] at h1 ⊢
  nlinarith

/-- The union bound for headed pieces. -/
theorem ph2 {c q k N : ℕ} (hc : 2 ≤ c) (hq : 2 ≤ q) (hk : 2 ≤ k)
    (hA : (10 ^ 7 : ℝ) * (c : ℝ) ^ 3 * q * Real.log k ≤ k) (hN : 1 ≤ N)
    (hNe : (N : ℝ) ≤ Real.exp (epsH c q k * k)) :
    ((c : ℝ) * N + (((k ^ 2 + 1) ^ DeltaH c N * (N + 1) : ℕ) : ℝ)) *
      (2 * Real.exp (-((k : ℝ) / (18400 * (c : ℝ) ^ 3)))) < 1 := by
  obtain ⟨hL, -, hX2, hck⟩ := base_facts hc hq hk hA
  have hL0 : 0 < Real.log k := by linarith
  obtain ⟨-, he2⟩ := epsH_bounds (k := k) hc hq hL0
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN : Real.log N ≤ epsH c q k * k := (Real.log_le_iff_le_exp (by positivity)).mpr hNe
  obtain ⟨hΔ, -⟩ := ph3 hc hq hk hA hN hlogN
  set X : ℝ := (k : ℝ) / (c : ℝ) ^ 3 with hXdef
  have hX0 : 0 ≤ X := by positivity
  have hε : epsH c q k * k ≤ X / (8 * 10 ^ 7) := by
    refine he2.trans ?_
    rw [show (k : ℝ) / ((c : ℝ) ^ 3 * q) = X / q by rw [hXdef]; ring]
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hk18400 : (k : ℝ) / (18400 * (c : ℝ) ^ 3) = X / 18400 := by rw [hXdef]; ring
  rw [hk18400]
  have h10 : Real.exp (-10) ≤ 1 / 11 := by
    have := Real.add_one_le_exp 10
    have e : Real.exp (-10) * Real.exp 10 = 1 := by rw [← Real.exp_add]; simp
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [Real.exp_pos (-10)]
  -- the first sum
  have hfirst : (c : ℝ) * N * (2 * Real.exp (-(X / 18400))) < 1 / 2 := by
    have h1 : (N : ℝ) ≤ Real.exp (X / (8 * 10 ^ 7)) := hNe.trans (Real.exp_le_exp.mpr hε)
    have h2 : X / (8 * 10 ^ 7) + -(X / 18400) ≤ -10 + -Real.log k := by nlinarith
    have h3 : Real.exp (X / (8 * 10 ^ 7)) * Real.exp (-(X / 18400)) ≤ Real.exp (-10) / k := by
      rw [← Real.exp_add]
      calc Real.exp (X / (8 * 10 ^ 7) + -(X / 18400)) ≤ Real.exp (-10 + -Real.log k) :=
            Real.exp_le_exp.mpr h2
        _ = Real.exp (-10) / k := by
            rw [Real.exp_add, Real.exp_neg (Real.log k), Real.exp_log hkpos, div_eq_mul_inv]
    have h4 : (c : ℝ) / k ≤ 1 / 2 := by
      rw [div_le_iff₀ hkpos]
      linarith
    calc (c : ℝ) * N * (2 * Real.exp (-(X / 18400)))
        ≤ c * Real.exp (X / (8 * 10 ^ 7)) * (2 * Real.exp (-(X / 18400))) := by gcongr
      _ = 2 * c * (Real.exp (X / (8 * 10 ^ 7)) * Real.exp (-(X / 18400))) := by ring
      _ ≤ 2 * c * (Real.exp (-10) / k) := by gcongr
      _ = 2 * ((c : ℝ) / k) * Real.exp (-10) := by ring
      _ ≤ 2 * (1 / 2) * (1 / 11) := by gcongr
      _ < 1 / 2 := by norm_num
  -- the second sum
  have hsecond : (((k ^ 2 + 1) ^ DeltaH c N * (N + 1) : ℕ) : ℝ) *
      (2 * Real.exp (-(X / 18400))) < 1 / 2 := by
    have h1 : ((k ^ 2 + 1 : ℕ) : ℝ) ≤ Real.exp (3 * Real.log k) := by
      rw [show 3 * Real.log k = Real.log ((k : ℝ) ^ 3) by rw [Real.log_pow]; push_cast; ring,
        Real.exp_log (by positivity)]
      push_cast
      nlinarith
    have h2 : (((k ^ 2 + 1) ^ DeltaH c N : ℕ) : ℝ) ≤
        Real.exp (3 * Real.log k * DeltaH c N) := by
      push_cast
      calc ((k : ℝ) ^ 2 + 1) ^ DeltaH c N ≤ (Real.exp (3 * Real.log k)) ^ DeltaH c N := by
            gcongr
            exact_mod_cast h1
        _ = Real.exp (3 * Real.log k * DeltaH c N) := by
            rw [← Real.exp_nat_mul]; ring_nf
    have h3 : 3 * Real.log k * DeltaH c N ≤ X * (42 / 10 ^ 6) + 6 * Real.log k := by
      have := mul_le_mul_of_nonneg_left hΔ (by positivity : (0 : ℝ) ≤ 3 * Real.log k)
      have e : 3 * Real.log k * (X / Real.log k * (14 / 10 ^ 6) + 2) =
          X * (42 / 10 ^ 6) + 6 * Real.log k := by field_simp; ring
      linarith
    have h4 : ((N + 1 : ℕ) : ℝ) ≤ 2 * Real.exp (X / (8 * 10 ^ 7)) := by
      push_cast
      have := hNe.trans (Real.exp_le_exp.mpr hε)
      linarith
    have h5 : X * (42 / 10 ^ 6) + 6 * Real.log k + X / (8 * 10 ^ 7) + -(X / 18400) ≤ -10 := by
      nlinarith
    calc (((k ^ 2 + 1) ^ DeltaH c N * (N + 1) : ℕ) : ℝ) * (2 * Real.exp (-(X / 18400)))
        = (((k ^ 2 + 1) ^ DeltaH c N : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) *
            (2 * Real.exp (-(X / 18400))) := by push_cast; ring
      _ ≤ Real.exp (X * (42 / 10 ^ 6) + 6 * Real.log k) * (2 * Real.exp (X / (8 * 10 ^ 7))) *
            (2 * Real.exp (-(X / 18400))) := by
          gcongr
          exact h2.trans (Real.exp_le_exp.mpr h3)
      _ = 4 * Real.exp (X * (42 / 10 ^ 6) + 6 * Real.log k + X / (8 * 10 ^ 7) + -(X / 18400)) := by
          simp only [Real.exp_add]; ring
      _ ≤ 4 * Real.exp (-10) := by gcongr
      _ < 1 / 2 := by linarith
  rw [add_mul]
  linarith

open Classical in
/-- **The one-sided lemma for headed pieces**, under the parameter conditions. -/
theorem osl_H {p q : ℕ} [Fact p.Prime] (hq : 2 ≤ q) (hpq : ¬ p ∣ q) (hc : 2 ≤ c) (hk : 0 < k)
    {𝒥 : Finset ι} {lab : ι → Fin k → Fin c'} {φ : ι → (Fin c' → ℕ) → ZMod p} (hN : 1 ≤ 𝒥.card)
    (hhead : ∀ J ∈ 𝒥, ((headL c (lab J)).card : ℝ) ≤ k / (4 * c))
    (hP2 : ((c : ℝ) * 𝒥.card + (((k ^ 2 + 1) ^ DeltaH c 𝒥.card * (𝒥.card + 1) : ℕ) : ℝ)) *
      (2 * Real.exp (-((k : ℝ) / (18400 * (c : ℝ) ^ 3)))) < 1)
    (hP3 : (DeltaH c 𝒥.card : ℝ) ≤ k / (3200 * (c : ℝ) ^ 3))
    (hP4 : (q : ℝ) * (40 * c * Real.log (2 * 𝒥.card) + 1) ≤ 37 / 1000 * k / (c : ℝ) ^ 2)
    {Y : Finset (Fin k)} {r : ℕ}
    (hF : ∀ u : Finset (Fin k), (u ∩ Y).card % q = r % q → youngSum 𝒥 lab φ u = 0)
    {x : Finset (Fin k)} (hgen : GenericH c 𝒥 lab Y x) : youngSum 𝒥 lab φ x = 0 := by
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0 : ℝ) < c := by linarith
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hΔ' : (DeltaH c 𝒥.card : ℝ) ≤ k / (1000 * c) := by
    refine hP3.trans (div_le_div_of_nonneg_left hkR.le (by positivity) ?_)
    nlinarith [pow_pos hc0 2]
  have h36 := events36H_term (𝒥 := 𝒥) (lab := lab) (Y := Y) (x := x) hc hk hgen
  have h38 := events38H_term (𝒥 := 𝒥) (lab := lab) (Y := Y) hc hk hgen hhead (ρ := rhoH c) hΔ'
  set Ev := events36H c 𝒥 lab ∪ events38H c 𝒥 lab Y (rhoH c) 40 (DeltaH c 𝒥.card) with hEv
  have hterm : ∀ e ∈ Ev, (0 < e.2 ∧ e.2 ≤ 1) ∧
      2 * Real.exp (-(e.2 ^ 2 * muR (Y \ x) (Yᶜ ∩ x) e.1 / (4 + 2 * e.2))) ≤
        2 * Real.exp (-((k : ℝ) / (18400 * (c : ℝ) ^ 3))) := by
    intro e he
    rcases mem_union.mp he with h | h
    · exact h36 e h
    · exact h38 e h
  have hsmall : ∑ e ∈ Ev, 2 * Real.exp (-(e.2 ^ 2 * muR (Y \ x) (Yᶜ ∩ x) e.1 / (4 + 2 * e.2)))
      < 1 := by
    calc ∑ e ∈ Ev, 2 * Real.exp (-(e.2 ^ 2 * muR (Y \ x) (Yᶜ ∩ x) e.1 / (4 + 2 * e.2)))
        ≤ ∑ e ∈ Ev, 2 * Real.exp (-((k : ℝ) / (18400 * (c : ℝ) ^ 3))) :=
          sum_le_sum fun e he => (hterm e he).2
      _ = Ev.card * (2 * Real.exp (-((k : ℝ) / (18400 * (c : ℝ) ^ 3)))) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ((c : ℝ) * 𝒥.card + (((k ^ 2 + 1) ^ DeltaH c 𝒥.card * (𝒥.card + 1) : ℕ) : ℝ)) *
          (2 * Real.exp (-((k : ℝ) / (18400 * (c : ℝ) ^ 3)))) := by
          gcongr
          have h1 := card_union_le (events36H c 𝒥 lab)
            (events38H c 𝒥 lab Y (rhoH c) 40 (DeltaH c 𝒥.card))
          have h2 := events36H_card c 𝒥 lab
          have h3 := events38H_card c 𝒥 lab Y (rhoH c) 40 (DeltaH c 𝒥.card)
          have h4 : Ev.card ≤ c * 𝒥.card + (k ^ 2 + 1) ^ DeltaH c 𝒥.card * (𝒥.card + 1) := by
            rw [hEv]; omega
          exact_mod_cast h4
      _ < 1 := hP2
  obtain ⟨σ, hσ, hgood⟩ := exists_match_conc (Y \ x) (Yᶜ ∩ x) Ev (fun e he => (hterm e he).1)
    hsmall
  refine osl_of_oracle hq hpq (rhoH_le_one (by omega)) hF hσ (m0H c 𝒥.card) (m0H_pos (by omega) hN)
    (oracle_H (by omega) hc hk hgen hhead hN hσ
      (fun J hJ b hbm hb => sigma36H hc hk hgen (fun e he => hgood e (mem_union_left _ he)) hJ hbm hb)
      (fun e he => hgood e (mem_union_right _ he)) hP3 hP4)

end MwHead

end EpRigidity
