import EpRigidity.Proofs.V5.K2BlockDecomp

/-!
# The window of levels

Give the block type `σ : Fin k → Fin r ⊕ Fin q₀` the weight `2^{lev σ}` (the number of its points);
the total weight is `q^k` with `q = 2r + q₀` (`sum_two_pow_lev`). Under these weights the level is a
binomial variable with parameter `p = 2r/q`: its weighted second moment about `kp` is
`k q^k p(1 − p)` (`second_moment`). By Chebyshev's inequality the block types with
`|lev σ − kp| ≤ √k` carry weight at least `(3/4) q^k` (`window_mass`).
-/

open Matrix

namespace EpRigidity

namespace K2Block

section Window

variable {r q₀ k : ℕ}

/-- The weight `2` of a core coordinate and `1` of a coordinate of size one. -/
def wt₁ (d : Fin r ⊕ Fin q₀) : ℝ := if d.isLeft then 2 else 1

/-- The centred indicator of a core coordinate. -/
def dev (p : ℝ) (d : Fin r ⊕ Fin q₀) : ℝ := (if d.isLeft then 1 else 0) - p

theorem prod_wt₁ (σ : Fin k → Fin r ⊕ Fin q₀) : ∏ i, wt₁ (σ i) = (2 : ℝ) ^ lev σ := by
  simp only [wt₁]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rfl

theorem sum_wt₁ : ∑ d : Fin r ⊕ Fin q₀, wt₁ d = 2 * r + q₀ := by
  simp [wt₁, Fintype.sum_sum_type]
  ring

theorem lev_sub (p : ℝ) (σ : Fin k → Fin r ⊕ Fin q₀) :
    (lev σ : ℝ) - k * p = ∑ i, dev p (σ i) := by
  simp only [dev, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
  rfl

theorem sum_wt_dev (p : ℝ) (hp : p * (2 * r + q₀) = 2 * r) :
    ∑ d : Fin r ⊕ Fin q₀, wt₁ d * dev p d = 0 := by
  simp [wt₁, dev, Fintype.sum_sum_type]
  linear_combination -hp

theorem sum_wt_dev_sq (p : ℝ) (hp : p * (2 * r + q₀) = 2 * r) :
    ∑ d : Fin r ⊕ Fin q₀, wt₁ d * dev p d ^ 2 = (2 * r + q₀) * (p * (1 - p)) := by
  simp [wt₁, dev, Fintype.sum_sum_type]
  linear_combination (2 * p - 1) * hp

/-- Weighted sums over block types factor over the coordinates. -/
theorem sum_prod_wt (G : Fin k → (Fin r ⊕ Fin q₀) → ℝ) :
    ∑ σ : Fin k → Fin r ⊕ Fin q₀, ∏ l, G l (σ l) = ∏ l, ∑ d, G l d :=
  (Fintype.prod_sum G).symm

theorem sum_two_pow_lev :
    ∑ σ : Fin k → Fin r ⊕ Fin q₀, (2 : ℝ) ^ lev σ = (2 * r + q₀ : ℝ) ^ k := by
  have h : ∀ σ : Fin k → Fin r ⊕ Fin q₀, (2 : ℝ) ^ lev σ = ∏ l, wt₁ (σ l) :=
    fun σ => (prod_wt₁ σ).symm
  rw [Finset.sum_congr rfl fun σ _ => h σ, sum_prod_wt, Finset.prod_const, sum_wt₁,
    Finset.card_univ, Fintype.card_fin]

theorem sum_wt_dev_sq_coord (p : ℝ) (hp : p * (2 * r + q₀) = 2 * r) (i : Fin k) :
    ∑ σ : Fin k → Fin r ⊕ Fin q₀, (2 : ℝ) ^ lev σ * dev p (σ i) ^ 2 =
      (2 * r + q₀ : ℝ) ^ k * (p * (1 - p)) := by
  have h1 : ∀ σ : Fin k → Fin r ⊕ Fin q₀, (2 : ℝ) ^ lev σ * dev p (σ i) ^ 2 =
      ∏ l, (wt₁ (σ l) * (if l = i then dev p (σ l) ^ 2 else 1)) := by
    intro σ
    rw [Finset.prod_mul_distrib, prod_wt₁, Finset.prod_ite_eq']
    simp
  rw [Finset.sum_congr rfl fun σ _ => h1 σ,
    sum_prod_wt (fun l d => wt₁ d * (if l = i then dev p d ^ 2 else 1))]
  have h2 : ∀ l, ∑ d : Fin r ⊕ Fin q₀, wt₁ d * (if l = i then dev p d ^ 2 else 1) =
      (2 * r + q₀ : ℝ) * (if l = i then p * (1 - p) else 1) := by
    intro l
    split_ifs
    · rw [sum_wt_dev_sq p hp]
    · simp only [mul_one]; exact sum_wt₁
  rw [Finset.prod_congr rfl fun l _ => h2 l, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  simp [Finset.prod_ite_eq']

theorem sum_wt_dev_cross (p : ℝ) (hp : p * (2 * r + q₀) = 2 * r) {i i' : Fin k} (hii : i ≠ i') :
    ∑ σ : Fin k → Fin r ⊕ Fin q₀, (2 : ℝ) ^ lev σ * (dev p (σ i) * dev p (σ i')) = 0 := by
  have h1 : ∀ σ : Fin k → Fin r ⊕ Fin q₀, (2 : ℝ) ^ lev σ * (dev p (σ i) * dev p (σ i')) =
      ∏ l, (wt₁ (σ l) * ((if l = i then dev p (σ l) else 1) *
        (if l = i' then dev p (σ l) else 1))) := by
    intro σ
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, prod_wt₁, Finset.prod_ite_eq',
      Finset.prod_ite_eq']
    simp
  rw [Finset.sum_congr rfl fun σ _ => h1 σ, sum_prod_wt (fun l d => wt₁ d *
    ((if l = i then dev p d else 1) * (if l = i' then dev p d else 1)))]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  have h2 : ∀ d : Fin r ⊕ Fin q₀, wt₁ d * ((if i = i then dev p d else 1) *
      (if i = i' then dev p d else 1)) = wt₁ d * dev p d := by
    intro d; simp [hii]
  rw [Finset.sum_congr rfl fun d _ => h2 d]
  exact sum_wt_dev p hp

/-- **The weighted second moment of the level.** -/
theorem second_moment (p : ℝ) (hp : p * (2 * r + q₀) = 2 * r) :
    ∑ σ : Fin k → Fin r ⊕ Fin q₀, (2 : ℝ) ^ lev σ * ((lev σ : ℝ) - k * p) ^ 2 =
      k * ((2 * r + q₀ : ℝ) ^ k * (p * (1 - p))) := by
  have h1 : ∀ σ : Fin k → Fin r ⊕ Fin q₀, (2 : ℝ) ^ lev σ * ((lev σ : ℝ) - k * p) ^ 2 =
      ∑ i, ∑ i', (2 : ℝ) ^ lev σ * (dev p (σ i) * dev p (σ i')) := by
    intro σ
    rw [lev_sub, sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun σ _ => h1 σ, Finset.sum_comm]
  have h2 : ∀ i : Fin k, ∑ σ : Fin k → Fin r ⊕ Fin q₀,
      ∑ i', (2 : ℝ) ^ lev σ * (dev p (σ i) * dev p (σ i')) =
        (2 * r + q₀ : ℝ) ^ k * (p * (1 - p)) := by
    intro i
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · rw [← sum_wt_dev_sq_coord p hp i]
      refine Finset.sum_congr rfl fun σ _ => ?_
      ring
    · intro i' _ hne
      exact sum_wt_dev_cross p hp (Ne.symm hne)
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- **Chebyshev's inequality for the level**: the block types with `|lev σ − kp| ≤ √k` carry
weight at least `(3/4) q^k`. -/
theorem window_mass (p : ℝ) (hp : p * (2 * r + q₀) = 2 * r) (hk : 1 ≤ k) :
    (3 / 4 : ℝ) * (2 * r + q₀) ^ k ≤
      ∑ σ : Fin k → Fin r ⊕ Fin q₀,
        if |(lev σ : ℝ) - k * p| ≤ Real.sqrt k then (2 : ℝ) ^ lev σ else 0 := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hp14 : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hQ0 : (0 : ℝ) ≤ (2 * r + q₀ : ℝ) ^ k := by positivity
  have hbad : ∀ σ : Fin k → Fin r ⊕ Fin q₀,
      (if |(lev σ : ℝ) - k * p| ≤ Real.sqrt k then 0 else (2 : ℝ) ^ lev σ) * k ≤
        (2 : ℝ) ^ lev σ * ((lev σ : ℝ) - k * p) ^ 2 := by
    intro σ
    split_ifs with h
    · rw [zero_mul]; positivity
    · have hs : Real.sqrt k < |(lev σ : ℝ) - k * p| := lt_of_not_ge h
      have h2 : (k : ℝ) ≤ ((lev σ : ℝ) - k * p) ^ 2 := by
        nlinarith [Real.sq_sqrt hkpos.le, sq_abs ((lev σ : ℝ) - k * p), Real.sqrt_nonneg (k : ℝ),
          abs_nonneg ((lev σ : ℝ) - k * p)]
      have h3 : (0 : ℝ) ≤ 2 ^ lev σ := by positivity
      exact mul_le_mul_of_nonneg_left h2 h3
  have hsum := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) => hbad σ
  rw [← Finset.sum_mul, second_moment p hp] at hsum
  have hbadsum : (∑ σ : Fin k → Fin r ⊕ Fin q₀,
      if |(lev σ : ℝ) - k * p| ≤ Real.sqrt k then 0 else (2 : ℝ) ^ lev σ) ≤
        (2 * r + q₀ : ℝ) ^ k / 4 := by
    have h1 : (k : ℝ) * ((2 * r + q₀ : ℝ) ^ k * (p * (1 - p))) ≤
        (k : ℝ) * ((2 * r + q₀ : ℝ) ^ k / 4) := by
      apply mul_le_mul_of_nonneg_left _ hkpos.le
      nlinarith
    have h2 := le_trans hsum h1
    rw [mul_comm] at h2
    exact le_of_mul_le_mul_left h2 hkpos
  have htot : (∑ σ : Fin k → Fin r ⊕ Fin q₀,
      if |(lev σ : ℝ) - k * p| ≤ Real.sqrt k then (2 : ℝ) ^ lev σ else 0) +
      (∑ σ : Fin k → Fin r ⊕ Fin q₀,
        if |(lev σ : ℝ) - k * p| ≤ Real.sqrt k then 0 else (2 : ℝ) ^ lev σ) =
        (2 * r + q₀ : ℝ) ^ k := by
    rw [← Finset.sum_add_distrib, ← sum_two_pow_lev]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs <;> ring
  linarith

/-- The number of points of the block types satisfying `P`. -/
theorem card_points (P : (Fin k → Fin r ⊕ Fin q₀) → Prop) [DecidablePred P] :
    (Fintype.card (Σ σ : {σ // P σ}, BVec (lev σ.1)) : ℝ) =
      ∑ σ : Fin k → Fin r ⊕ Fin q₀, if P σ then (2 : ℝ) ^ lev σ else 0 := by
  rw [Fintype.card_sigma, Nat.cast_sum]
  simp only [card_BVec, Nat.cast_pow, Nat.cast_ofNat]
  rw [← Finset.sum_filter,
    Finset.sum_subtype (p := P) (Finset.univ.filter P) (fun x => by simp)
      (fun σ => (2 : ℝ) ^ lev σ)]

end Window

end K2Block

end EpRigidity
