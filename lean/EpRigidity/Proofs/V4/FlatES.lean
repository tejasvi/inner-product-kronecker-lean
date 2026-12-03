import EpRigidity.Proofs.V4.FlatEsseen
import EpRigidity.Statements.S7Flat

/-!
# Lemma 7.15 (power-law sums)

Let `α > 1/2`, `0 < c₀ ≤ c₁`, `s > 0`, `n₁ ≥ 4`, and let `i_1, …, i_{n₁}` be distinct coordinates
with `c₀ s n^{−α} ≤ |u_{i_n}| ≤ c₁ s n^{−α}`.

**The characteristic function** (`prod_cos_le`). For `|θ| ≤ 1/(2λ)` with
`λ ≥ (c₁/π)(4/n₁)^α s`, put `t = s|θ|` and let `n₀ ≥ 1` be least with `c₁t ≤ π n₀^α`; the range of
`λ` gives `n₀ ≤ ⌈n₁/4⌉`, so `2n₀ − 1 ≤ n₁`.
* If `n₀ = 1` then `t ≤ π/c₁`, and the trivial bound `∏ |cos| ≤ 1` suffices.
* If `n₀ ≥ 2` then `c₁ t > π(n₀ − 1)^α ≥ π(n₀/2)^α`. For the ranks `n ∈ [n₀, 2n₀ − 1]` we have
  `|θu_{i_n}/2| ≤ c₁tn₀^{−α}/2 ≤ π/2`, so `|cos(θu_{i_n}/2)| ≤ e^{−θ²u_{i_n}²/8}`, and
  `θ²u_{i_n}² ≥ (tc₀(2n₀)^{−α})² ≥ (πc₀4^{−α}/c₁)² = 8c`. Hence `∏ |cos| ≤ e^{−cn₀}`, while
  `t² ≤ (π/c₁)² n₀^{2α} ≤ (π/c₁)² n₀^J` with `J = ⌈2α⌉`, and `e^{−cn₀} n₀^J ≤ J!/c^J`.
In both cases `∏_j |cos(θu_j/2)| ≤ K/(1 + (sθ)²)` with `K = 1 + (π/c₁)²(1 + J!/c^J)`.

**The lemma.** Esseen's inequality with this Cauchy majorant (`card_window_cauchy`) gives
`#{x : |⟨u_I, x⟩ − a| ≤ ε} ≤ C_ES (ε/s) 2^k` for the restriction `u_I` of `u` to
`I = {i_1, …, i_{n₁}}` and every `a`, with `C_ES = (96/95)²·2πK`. Conditioning on `ω` and on
`x_{[k]∖I}` (an involution exchanging the coordinates in `I` of two vectors) transfers the bound to
`|⟨u, x⟩ − Z| ≤ ε`, as `⟨u, x⟩ − Z = ⟨u_I, x⟩ − (Z − ⟨u − u_I, x⟩)` and the second term depends
only on `ω` and `x_{[k]∖I}`.
-/

open Real Finset

namespace EpRigidity

namespace FlatES

open TP Classical

/-- The decay constant `c = (π c₀ 4^{−α}/c₁)²/8`. -/
noncomputable def decC (α c₀ c₁ : ℝ) : ℝ := (π * c₀ * (1 / 4 : ℝ) ^ α / c₁) ^ 2 / 8

/-- The constant `K = 1 + (π/c₁)² (1 + J!/c^J)` of the Cauchy majorant, `J = ⌈2α⌉`. -/
noncomputable def cauchyK (α c₀ c₁ : ℝ) : ℝ :=
  1 + (π / c₁) ^ 2 * (1 + ((Nat.ceil (2 * α)).factorial : ℝ) / decC α c₀ c₁ ^ (Nat.ceil (2 * α)))

theorem decC_pos {α c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) : 0 < decC α c₀ c₁ := by
  unfold decC
  have : 0 < π * c₀ * (1 / 4 : ℝ) ^ α / c₁ := by positivity
  positivity

/-- `(n^α)² ≤ n^{⌈2α⌉}` for `n ≥ 1`. -/
theorem rpow_sq_le_pow {α : ℝ} {x : ℝ} (hx : 1 ≤ x) :
    (x ^ α) ^ 2 ≤ x ^ (Nat.ceil (2 * α)) := by
  have hx0 : 0 ≤ x := by linarith
  rw [← Real.rpow_natCast (x ^ α) 2, ← Real.rpow_mul hx0, ← Real.rpow_natCast x]
  refine Real.rpow_le_rpow_of_exponent_le hx ?_
  have := Nat.le_ceil (2 * α)
  push_cast
  linarith

/-- `e^{−cx} x^J ≤ J!/c^J` for `c > 0`, `x ≥ 0`. -/
theorem exp_neg_mul_pow_le {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : 0 ≤ x) (J : ℕ) :
    exp (-(c * x)) * x ^ J ≤ (J.factorial : ℝ) / c ^ J := by
  have h := Real.pow_div_factorial_le_exp (c * x) (mul_nonneg hc.le hx) J
  have hf : (0 : ℝ) < J.factorial := by exact_mod_cast Nat.factorial_pos J
  have hcJ : 0 < c ^ J := pow_pos hc J
  rw [div_le_iff₀ hf, mul_pow] at h
  rw [le_div_iff₀ hcJ]
  have he : exp (-(c * x)) * exp (c * x) = 1 := by rw [← Real.exp_add]; simp
  have hepos : 0 < exp (-(c * x)) := exp_pos _
  calc exp (-(c * x)) * x ^ J * c ^ J = exp (-(c * x)) * (c ^ J * x ^ J) := by ring
    _ ≤ exp (-(c * x)) * (exp (c * x) * J.factorial) :=
        mul_le_mul_of_nonneg_left h hepos.le
    _ = J.factorial := by rw [← mul_assoc, he, one_mul]

/-- Dropping factors in `[0, 1]` from a product. -/
theorem prod_le_prod_subset {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ)
    (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) (S : Finset ι) : ∏ i, f i ≤ ∏ i ∈ S, f i := by
  rw [← Finset.prod_sdiff (subset_univ S)]
  refine mul_le_of_le_one_left (Finset.prod_nonneg fun i _ => h0 i) ?_
  exact Finset.prod_le_one₀ (fun i _ => h0 i) fun i _ => h1 i

/-- The rank estimate `(n₀/2)^α (2n₀)^{−α} = 4^{−α}`. -/
theorem rank_ratio {α : ℝ} {n : ℝ} (hn : 0 < n) :
    (n / 2) ^ α * (2 * n) ^ (-α) = (1 / 4 : ℝ) ^ α := by
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, ← Real.div_rpow (by positivity)
    (by positivity)]
  congr 1
  field_simp
  ring

/-- **The characteristic function of a power-law sum** has the Cauchy majorant
`K/(1 + (sθ)²)` on `|θ| ≤ 1/(2λ)`. -/
theorem prod_cos_le {α c₀ c₁ : ℝ} (hα : 1 / 2 < α) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ c₁)
    {s lam : ℝ} {n₁ k : ℕ} (hs : 0 < s) (hn₁ : 4 ≤ n₁) (u : Fin k → ℝ) (i : Fin n₁ → Fin k)
    (hi : Function.Injective i)
    (hu : ∀ n : Fin n₁, c₀ * s * (((n : ℕ) : ℝ) + 1) ^ (-α) ≤ |u (i n)| ∧
      |u (i n)| ≤ c₁ * s * (((n : ℕ) : ℝ) + 1) ^ (-α))
    (hlam : c₁ / π * (4 / (n₁ : ℝ)) ^ α * s ≤ lam) (θ : ℝ) (hθ : |θ| ≤ 1 / (2 * lam)) :
    ∏ j, |cos (θ * u j / 2)| ≤ cauchyK α c₀ c₁ * (1 + (s * θ) ^ 2)⁻¹ := by
  have hα0 : 0 < α := by linarith
  have hc₁ : 0 < c₁ := lt_of_lt_of_le hc₀ hc₀₁
  have hn₁r : (4 : ℝ) ≤ n₁ := by exact_mod_cast hn₁
  have hlampos : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  set t : ℝ := s * |θ| with ht
  have ht0 : 0 ≤ t := by positivity
  have hst : (s * θ) ^ 2 = t ^ 2 := by rw [ht, mul_pow, mul_pow, sq_abs]
  set c : ℝ := decC α c₀ c₁ with hcdef
  have hc : 0 < c := decC_pos hc₀ hc₁
  set J : ℕ := Nat.ceil (2 * α) with hJ
  have hK : cauchyK α c₀ c₁ = 1 + (π / c₁) ^ 2 * (1 + (J.factorial : ℝ) / c ^ J) := rfl
  have hJc : 0 ≤ (J.factorial : ℝ) / c ^ J := by positivity
  -- the goal in the form `∏ · (1 + t²) ≤ K`
  have hprod0 : 0 ≤ ∏ j, |cos (θ * u j / 2)| := Finset.prod_nonneg fun j _ => abs_nonneg _
  suffices hsuff : (∏ j, |cos (θ * u j / 2)|) * (1 + t ^ 2) ≤ cauchyK α c₀ c₁ by
    rw [hst, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact hsuff
  -- the least admissible rank
  set m₁ : ℕ := ⌈(n₁ : ℝ) / 4⌉₊ with hm₁
  have hm₁1 : 1 ≤ m₁ := by
    rw [hm₁, Nat.one_le_iff_ne_zero, ne_eq, Nat.ceil_eq_zero, not_le]
    positivity
  have hm₁lt : (m₁ : ℝ) < n₁ / 4 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hct : c₁ * t ≤ c₁ * s / (2 * lam) := by
    have : |θ| * s ≤ 1 / (2 * lam) * s := mul_le_mul_of_nonneg_right hθ hs.le
    calc c₁ * t = c₁ * (|θ| * s) := by rw [ht]; ring
      _ ≤ c₁ * (1 / (2 * lam) * s) := mul_le_mul_of_nonneg_left this hc₁.le
      _ = c₁ * s / (2 * lam) := by ring
  have hPm₁ : 1 ≤ m₁ ∧ c₁ * t ≤ π * (m₁ : ℝ) ^ α := by
    refine ⟨hm₁1, le_trans hct ?_⟩
    rw [div_le_iff₀ (by positivity)]
    have hq : 1 ≤ 4 / (n₁ : ℝ) * m₁ := by
      have : (n₁ : ℝ) / 4 ≤ m₁ := Nat.le_ceil _
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    have hq' : 1 ≤ (4 / (n₁ : ℝ)) ^ α * (m₁ : ℝ) ^ α := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.one_le_rpow hq hα0.le
    have hcs : 0 ≤ c₁ * s := by positivity
    calc c₁ * s ≤ 2 * (c₁ * s) * ((4 / (n₁ : ℝ)) ^ α * (m₁ : ℝ) ^ α) := by nlinarith
      _ = π * (m₁ : ℝ) ^ α * (2 * (c₁ / π * (4 / (n₁ : ℝ)) ^ α * s)) := by
          field_simp
      _ ≤ π * (m₁ : ℝ) ^ α * (2 * lam) := by
          have : 0 ≤ π * (m₁ : ℝ) ^ α := by positivity
          exact mul_le_mul_of_nonneg_left (by linarith) this
  have hex : ∃ m : ℕ, 1 ≤ m ∧ c₁ * t ≤ π * (m : ℝ) ^ α := ⟨m₁, hPm₁⟩
  set n₀ : ℕ := Nat.find hex with hn₀
  have hP0 : 1 ≤ n₀ ∧ c₁ * t ≤ π * (n₀ : ℝ) ^ α := Nat.find_spec hex
  have hn₀m₁ : n₀ ≤ m₁ := Nat.find_min' hex hPm₁
  have hmin : ∀ m < n₀, ¬ (1 ≤ m ∧ c₁ * t ≤ π * (m : ℝ) ^ α) := fun m hm => Nat.find_min hex hm
  -- `t ≤ π n₀^α / c₁`
  have htup : t ≤ π * (n₀ : ℝ) ^ α / c₁ := by
    rw [le_div_iff₀ hc₁]
    linarith [hP0.2]
  rcases Nat.lt_or_ge n₀ 2 with hlt | hge
  · -- `n₀ = 1`
    have h1 : n₀ = 1 := by have := hP0.1; omega
    have htle : t ≤ π / c₁ := by
      have := htup
      rw [h1, Nat.cast_one, Real.one_rpow, mul_one] at this
      exact this
    have hprod1 : ∏ j, |cos (θ * u j / 2)| ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ => abs_nonneg _) fun j _ => abs_cos_le_one _
    have ht2 : t ^ 2 ≤ (π / c₁) ^ 2 := pow_le_pow_left₀ ht0 htle 2
    calc (∏ j, |cos (θ * u j / 2)|) * (1 + t ^ 2) ≤ 1 * (1 + t ^ 2) :=
          mul_le_mul_of_nonneg_right hprod1 (by positivity)
      _ ≤ cauchyK α c₀ c₁ := by
          rw [hK, mul_add, mul_one]
          have : 0 ≤ (π / c₁) ^ 2 * ((J.factorial : ℝ) / c ^ J) := by positivity
          linarith
  · -- `n₀ ≥ 2`
    have hn₀r : (2 : ℝ) ≤ n₀ := by exact_mod_cast hge
    have hn₀pos : (0 : ℝ) < n₀ := by linarith
    have hnot := hmin (n₀ - 1) (by omega)
    have hlow : π * (((n₀ - 1 : ℕ) : ℝ)) ^ α < c₁ * t := by
      by_contra hcon
      exact hnot ⟨by omega, not_lt.mp hcon⟩
    -- the window `n₀ - 1 + j`, `j < n₀`, lies in `[0, n₁)`
    have hwin : 2 * n₀ ≤ n₁ + 1 := by
      have h4 : (4 : ℝ) * n₀ < n₁ + 4 := by
        have : (n₀ : ℝ) ≤ m₁ := by exact_mod_cast hn₀m₁
        linarith
      have h4' : 4 * n₀ < n₁ + 4 := by exact_mod_cast h4
      omega
    let e : Fin n₀ → Fin n₁ := fun j => ⟨n₀ - 1 + j, by omega⟩
    have he : Function.Injective e := by
      intro a b hab
      simp only [e, Fin.mk.injEq] at hab
      exact Fin.ext (by omega)
    have hie : Function.Injective (i ∘ e) := hi.comp he
    -- the rank `n₀ + j` of `e j`
    have hrank : ∀ j : Fin n₀, (((e j : ℕ) : ℝ) + 1) = (n₀ : ℝ) + j := by
      intro j
      simp only [e]
      have : n₀ - 1 + (j : ℕ) + 1 = n₀ + j := by omega
      exact_mod_cast this
    -- the factor bound
    have hfac : ∀ j : Fin n₀, |cos (θ * u (i (e j)) / 2)| ≤ exp (-c) := by
      intro j
      obtain ⟨hlo, hhi⟩ := hu (e j)
      rw [hrank j] at hlo hhi
      have hmj : (n₀ : ℝ) ≤ (n₀ : ℝ) + j := by have := (j : ℕ).cast_nonneg (α := ℝ); linarith
      have hmj2 : (n₀ : ℝ) + j ≤ 2 * n₀ := by
        have : (j : ℝ) < n₀ := by exact_mod_cast j.isLt
        linarith
      -- upper bound on the weight
      have hup : |u (i (e j))| ≤ c₁ * s * (n₀ : ℝ) ^ (-α) := by
        refine le_trans hhi (mul_le_mul_of_nonneg_left ?_ (by positivity))
        exact Real.rpow_le_rpow_of_nonpos hn₀pos hmj (by linarith)
      have hz : |θ * u (i (e j)) / 2| ≤ π / 2 := by
        rw [abs_div, abs_mul, abs_two]
        have h1 : |θ| * |u (i (e j))| ≤ c₁ * t * (n₀ : ℝ) ^ (-α) := by
          calc |θ| * |u (i (e j))| ≤ |θ| * (c₁ * s * (n₀ : ℝ) ^ (-α)) :=
                mul_le_mul_of_nonneg_left hup (abs_nonneg _)
            _ = c₁ * t * (n₀ : ℝ) ^ (-α) := by rw [ht]; ring
        have h2 : c₁ * t * (n₀ : ℝ) ^ (-α) ≤ π := by
          have hinv : (n₀ : ℝ) ^ α * (n₀ : ℝ) ^ (-α) = 1 := by
            rw [Real.rpow_neg hn₀pos.le, mul_inv_cancel₀ (by positivity)]
          calc c₁ * t * (n₀ : ℝ) ^ (-α) ≤ π * (n₀ : ℝ) ^ α * (n₀ : ℝ) ^ (-α) :=
                mul_le_mul_of_nonneg_right hP0.2 (by positivity)
            _ = π := by rw [mul_assoc, hinv, mul_one]
        linarith
      refine le_trans (ActEsseen.abs_cos_le_exp_half hz) ?_
      rw [Real.exp_le_exp, neg_le_neg_iff]
      -- lower bound on the weight
      have hlo' : c₀ * s * (2 * (n₀ : ℝ)) ^ (-α) ≤ |u (i (e j))| := by
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hlo
        exact Real.rpow_le_rpow_of_nonpos (by positivity) hmj2 (by linarith)
      -- `t c₀ (2n₀)^{−α} ≥ π c₀ 4^{−α}/c₁`
      have hn₀half : (n₀ : ℝ) / 2 ≤ ((n₀ - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        linarith
      have hD : π * c₀ * (1 / 4 : ℝ) ^ α / c₁ ≤ t * (c₀ * (2 * (n₀ : ℝ)) ^ (-α)) := by
        have hpow : ((n₀ : ℝ) / 2) ^ α ≤ (((n₀ - 1 : ℕ) : ℝ)) ^ α :=
          Real.rpow_le_rpow (by positivity) hn₀half hα0.le
        have htl : π * ((n₀ : ℝ) / 2) ^ α / c₁ ≤ t := by
          rw [div_le_iff₀ hc₁]
          nlinarith [Real.pi_pos]
        rw [← rank_ratio hn₀pos]
        calc π * c₀ * (((n₀ : ℝ) / 2) ^ α * (2 * (n₀ : ℝ)) ^ (-α)) / c₁
            = π * ((n₀ : ℝ) / 2) ^ α / c₁ * (c₀ * (2 * (n₀ : ℝ)) ^ (-α)) := by ring
          _ ≤ t * (c₀ * (2 * (n₀ : ℝ)) ^ (-α)) :=
              mul_le_mul_of_nonneg_right htl (by positivity)
      have hD0 : 0 ≤ π * c₀ * (1 / 4 : ℝ) ^ α / c₁ := by positivity
      have hsq : (π * c₀ * (1 / 4 : ℝ) ^ α / c₁) ^ 2 ≤ (θ * u (i (e j))) ^ 2 := by
        have h1 : t * (c₀ * (2 * (n₀ : ℝ)) ^ (-α)) ≤ |θ * u (i (e j))| := by
          rw [abs_mul]
          calc t * (c₀ * (2 * (n₀ : ℝ)) ^ (-α)) = |θ| * (c₀ * s * (2 * (n₀ : ℝ)) ^ (-α)) := by
                rw [ht]; ring
            _ ≤ |θ| * |u (i (e j))| := mul_le_mul_of_nonneg_left hlo' (abs_nonneg _)
        rw [← sq_abs (θ * u (i (e j)))]
        exact pow_le_pow_left₀ hD0 (le_trans hD h1) 2
      rw [hcdef]
      unfold decC
      have : (θ * u (i (e j)) / 2) ^ 2 / 2 = (θ * u (i (e j))) ^ 2 / 8 := by ring
      rw [this]
      exact div_le_div_of_nonneg_right hsq (by norm_num)
    -- the product over the window
    have hwprod : ∏ j, |cos (θ * u j / 2)| ≤ exp (-(c * n₀)) := by
      refine le_trans (prod_le_prod_subset _ (fun j => abs_nonneg _) (fun j => abs_cos_le_one _)
        ((univ : Finset (Fin n₀)).image (i ∘ e))) ?_
      rw [Finset.prod_image fun a _ b _ hab => hie hab]
      calc ∏ j : Fin n₀, |cos (θ * u ((i ∘ e) j) / 2)| ≤ ∏ _j : Fin n₀, exp (-c) :=
            Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) fun j _ => hfac j
        _ = exp (-(c * n₀)) := by
            rw [Finset.prod_const, card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
            ring_nf
    -- `t² ≤ (π/c₁)² n₀^J`
    have ht2 : t ^ 2 ≤ (π / c₁) ^ 2 * (n₀ : ℝ) ^ J := by
      have h1 : t ^ 2 ≤ (π * (n₀ : ℝ) ^ α / c₁) ^ 2 := pow_le_pow_left₀ ht0 htup 2
      have h2 : ((n₀ : ℝ) ^ α) ^ 2 ≤ (n₀ : ℝ) ^ J := rpow_sq_le_pow (α := α) (by linarith)
      calc t ^ 2 ≤ (π * (n₀ : ℝ) ^ α / c₁) ^ 2 := h1
        _ = (π / c₁) ^ 2 * ((n₀ : ℝ) ^ α) ^ 2 := by ring
        _ ≤ (π / c₁) ^ 2 * (n₀ : ℝ) ^ J := mul_le_mul_of_nonneg_left h2 (by positivity)
    have hexp := exp_neg_mul_pow_le hc hn₀pos.le J
    have he1 : exp (-(c * n₀)) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]
      positivity
    calc (∏ j, |cos (θ * u j / 2)|) * (1 + t ^ 2)
        ≤ exp (-(c * n₀)) * (1 + (π / c₁) ^ 2 * (n₀ : ℝ) ^ J) := by
          refine mul_le_mul hwprod (by linarith) (by positivity) (exp_pos _).le
      _ = exp (-(c * n₀)) + (π / c₁) ^ 2 * (exp (-(c * n₀)) * (n₀ : ℝ) ^ J) := by ring
      _ ≤ 1 + (π / c₁) ^ 2 * ((J.factorial : ℝ) / c ^ J) := by
          have : 0 ≤ (π / c₁) ^ 2 := by positivity
          have := mul_le_mul_of_nonneg_left hexp this
          linarith
      _ ≤ cauchyK α c₀ c₁ := by
          rw [hK, mul_add, mul_one]
          have : 0 ≤ (π / c₁) ^ 2 := by positivity
          linarith

/-! ## Conditioning and the lemma -/

/-- **Small balls given `x_H`**, for any uniform small-ball bound `B`: if `u` vanishes on `H`,
`z(x)` depends only on `x_H`, and every window `|⟨u, x⟩ − a| ≤ λ` contains at most `B` vectors,
then at most `B` vectors have `|⟨u, x⟩ − z(x)| ≤ λ`. -/
theorem card_window_cond_gen {k : ℕ} (u : Fin k → ℝ) (H : Finset (Fin k))
    (hu0 : ∀ i ∈ H, u i = 0) (z : BVec k → ℝ)
    (hz : ∀ x x' : BVec k, (∀ i ∈ H, x i = x' i) → z x = z x') (lam B : ℝ)
    (hB : ∀ a : ℝ, ((univ.filter fun x : BVec k => |∑ i, u i * bval x i - a| ≤ lam).card : ℝ) ≤ B) :
    ((univ.filter fun x : BVec k => |∑ i, u i * bval x i - z x| ≤ lam).card : ℝ) ≤ B := by
  set E := univ.filter fun x : BVec k => |∑ i, u i * bval x i - z x| ≤ lam with hE
  set P := univ.filter fun p : BVec k × BVec k => |∑ i, u i * bval p.2 i - z p.1| ≤ lam with hP
  set σ : BVec k × BVec k → BVec k × BVec k :=
    fun p => (ActLemma.mixOn H p.1 p.2, ActLemma.mixOn H p.2 p.1) with hσ
  have hσσ : ∀ p, σ (σ p) = p := by
    intro p
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
      by_cases hi : i ∈ H <;> simp [hσ, ActLemma.mixOn, hi]
  have hS : ∀ x x' : BVec k,
      ∑ i, u i * bval (ActLemma.mixOn H x x') i = ∑ i, u i * bval x' i := by
    intro x x'
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ H
    · simp [hu0 i hi]
    · simp only [bval, ActLemma.mixOn, hi, ↓reduceIte]
  have hZ : ∀ x x' : BVec k, z (ActLemma.mixOn H x x') = z x :=
    fun x x' => hz _ _ fun i hi => by simp [ActLemma.mixOn, hi]
  have hcardP : P.card = E.card * 2 ^ k := by
    have h1 : P.card = (E ×ˢ (univ : Finset (BVec k))).card := by
      refine Finset.card_nbij' σ σ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [hP, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
        simp only [hE, coe_product, coe_filter, mem_univ, true_and, coe_univ, Set.mem_prod,
          Set.mem_ofPred_eq, Set.mem_univ, and_true, hσ]
        rw [hS, hZ]
        exact hp
      · intro p hp
        simp only [hE, coe_product, coe_filter, mem_univ, true_and, coe_univ, Set.mem_prod,
          Set.mem_ofPred_eq, Set.mem_univ, and_true] at hp
        simp only [hP, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, hσ]
        rw [hS, hZ]
        exact hp
      · intro p _
        exact hσσ p
      · intro p _
        exact hσσ p
    rw [h1, card_product, card_univ, ActLemma.card_bvec]
  have hPle : (P.card : ℝ) ≤ 2 ^ k * B := by
    rw [hP, ActLemma.card_filter_pairs (fun x x' : BVec k => |∑ i, u i * bval x' i - z x| ≤ lam)]
    push_cast
    calc ∑ x : BVec k, ((univ.filter fun x' : BVec k =>
            |∑ i, u i * bval x' i - z x| ≤ lam).card : ℝ)
        ≤ ∑ _x : BVec k, B := Finset.sum_le_sum fun x _ => hB (z x)
      _ = 2 ^ k * B := by
          rw [Finset.sum_const, card_univ, ActLemma.card_bvec, nsmul_eq_mul]
          push_cast
          ring
  rw [hcardP] at hPle
  push_cast at hPle
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  nlinarith

/-- Small balls for a power-law sum, for Boolean vectors and any target. -/
theorem card_window_powerlaw {α c₀ c₁ : ℝ} (hα : 1 / 2 < α) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ c₁)
    {s lam : ℝ} {n₁ k : ℕ} (hs : 0 < s) (hn₁ : 4 ≤ n₁) (u : Fin k → ℝ) (i : Fin n₁ → Fin k)
    (hi : Function.Injective i)
    (hu : ∀ n : Fin n₁, c₀ * s * (((n : ℕ) : ℝ) + 1) ^ (-α) ≤ |u (i n)| ∧
      |u (i n)| ≤ c₁ * s * (((n : ℕ) : ℝ) + 1) ^ (-α))
    (hlam : c₁ / π * (4 / (n₁ : ℝ)) ^ α * s ≤ lam) (a : ℝ) :
    ((univ.filter fun x : BVec k => |∑ j, u j * bval x j - a| ≤ lam).card : ℝ) ≤
      (96 / 95) ^ 2 * (2 * π * cauchyK α c₀ c₁) * (lam / s) * 2 ^ k := by
  have hc₁ : 0 < c₁ := lt_of_lt_of_le hc₀ hc₀₁
  have hlampos : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  have h := FlatEsseen.card_window_cauchy k u a lam s (cauchyK α c₀ c₁) hlampos hs
    (fun θ hθ => prod_cos_le hα hc₀ hc₀₁ hs hn₁ u i hi hu hlam θ hθ)
  have hle : (univ.filter fun x : BVec k => |∑ j, u j * bval x j - a| ≤ lam).card ≤
      (univ.filter fun S : Finset (Fin k) => |∑ j ∈ S, u j - a| ≤ lam).card := by
    rw [← card_image_of_injective _ DT.toSet_injective]
    apply card_le_card
    intro S hS
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hS
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    rwa [DT.sum_toSet]
  calc _ ≤ ((univ.filter fun S : Finset (Fin k) => |∑ j ∈ S, u j - a| ≤ lam).card : ℝ) := by
        exact_mod_cast hle
    _ ≤ _ := h

end FlatES

open FlatES in
/-- **Lemma 7.15** (power-law sums), with `C_ES = (96/95)²·2πK(α, c₀, c₁)`. -/
theorem tp_lem_es_holds : tp_lem_es := by
  intro α c₀ c₁ hα hc₀ hc₀₁
  refine ⟨(96 / 95) ^ 2 * (2 * π * cauchyK α c₀ c₁), ?_⟩
  intro s n₁ k hs hn₁ u i hi hu Ω _ _ Z hZ ε hε
  have hc₁ : 0 < c₁ := lt_of_lt_of_le hc₀ hc₀₁
  have hεpos : 0 < ε := lt_of_lt_of_le (by positivity) hε
  set I : Finset (Fin k) := univ.image i with hI
  set H : Finset (Fin k) := univ \ I with hH
  have hmemH : ∀ j, j ∈ H ↔ ∀ n, i n ≠ j := by
    intro j
    simp only [hH, hI, mem_sdiff, mem_univ, true_and, mem_image, not_exists]
  set uI : Fin k → ℝ := zeroOn H u with huI
  have huI0 : ∀ j ∈ H, uI j = 0 := fun j hj => by simp [huI, zeroOn, hj]
  have huIi : ∀ n, uI (i n) = u (i n) := by
    intro n
    have : i n ∉ H := fun h => (hmemH _).mp h n rfl
    simp [huI, zeroOn, this]
  have hu' : ∀ n : Fin n₁, c₀ * s * (((n : ℕ) : ℝ) + 1) ^ (-α) ≤ |uI (i n)| ∧
      |uI (i n)| ≤ c₁ * s * (((n : ℕ) : ℝ) + 1) ^ (-α) := fun n => by rw [huIi]; exact hu n
  set B : ℝ := (96 / 95) ^ 2 * (2 * π * cauchyK α c₀ c₁) * (ε / s) * 2 ^ k with hB
  -- for each `ω`
  have hω : ∀ ω : Ω, ((univ.filter fun x : BVec k =>
      |∑ j, u j * bval x j - Z ω x| ≤ ε).card : ℝ) ≤ B := by
    intro ω
    set z : BVec k → ℝ := fun x => Z ω x - ∑ j, (u j - uI j) * bval x j with hz
    have hsplit : ∀ x : BVec k, ∑ j, u j * bval x j - Z ω x = ∑ j, uI j * bval x j - z x := by
      intro x
      simp only [hz, sub_mul, Finset.sum_sub_distrib]
      ring
    have hzdep : ∀ x x' : BVec k, (∀ j ∈ H, x j = x' j) → z x = z x' := by
      intro x x' hxx
      simp only [hz]
      have h1 : Z ω x = Z ω x' := hZ ω x x' fun j hj => hxx j ((hmemH j).mpr hj)
      have h2 : ∑ j, (u j - uI j) * bval x j = ∑ j, (u j - uI j) * bval x' j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ H
        · simp only [bval, hxx j hj]
        · simp [huI, zeroOn, hj]
      rw [h1, h2]
    have := card_window_cond_gen uI H huI0 z hzdep ε B
      (fun a => card_window_powerlaw hα hc₀ hc₀₁ hs hn₁ uI i hi hu' hε a)
    simpa only [hsplit] using this
  -- sum over `ω`
  have hcount : ((univ.filter fun p : Ω × BVec k =>
      |∑ j, u j * bval p.2 j - Z p.1 p.2| ≤ ε).card : ℝ) ≤ Fintype.card Ω * B := by
    rw [ActLemma.card_filter_pairs (fun ω (x : BVec k) => |∑ j, u j * bval x j - Z ω x| ≤ ε)]
    push_cast
    calc ∑ ω : Ω, ((univ.filter fun x : BVec k => |∑ j, u j * bval x j - Z ω x| ≤ ε).card : ℝ)
        ≤ ∑ _ω : Ω, B := Finset.sum_le_sum fun ω _ => hω ω
      _ = Fintype.card Ω * B := by rw [Finset.sum_const, card_univ, nsmul_eq_mul]
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ (Fintype.card Ω : ℝ) * B := hcount
    _ = (96 / 95) ^ 2 * (2 * π * cauchyK α c₀ c₁) * ε / s * ((Fintype.card Ω : ℝ) * 2 ^ k) := by
        rw [hB]
        ring

end EpRigidity
