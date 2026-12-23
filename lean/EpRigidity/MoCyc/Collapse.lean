import EpRigidity.MoCyc.Visible

/-!
# Theorem 3.44, Steps 0 and 1: the algebra

* `interp3` — interpolation on `𝔽₃`: every `G : 𝔽₃ → 𝔽₃` is `G(t) = γ₀ + γ₁ t + γ₂ t²` with `γ₀ = G(0)`,
  `γ₁ = 2(G(1) − G(2))`, `γ₂ = 2(G(0) + G(1) + G(2))`.
* `affine_collapse` — Step 1: for affine forms `ℓ_j(z) = c_j + ∑_ρ z_ρ d_{jρ}` over `𝔽₃` and
  `Φ(z) = ∑_j a_j (γ₀_j + γ₁_j ℓ_j + γ₂_j ℓ_j²)`, if `∑_j a_j γ₂_j d_{jρ} d_{jσ} = 0` for all `ρ ≠ σ` (the
  signed sets are pairwise orthogonal for the quadratic part), then `Φ(z) = μ + ∑_ρ λ_ρ z_ρ` whenever every
  `z_ρ² = z_ρ`.
* `cyclic_iff` — Step 0: `S mod 6 ∈ {a, a+1, a+2}` if and only if
  `S + [S ≡ r₀ (mod 3)] ≡ a (mod 2)`, with `r₀ = a + 1 mod 3` (`r0`).
* `rep3_cast` — the representative `rep3 t ∈ {0, ±1}` reduces to `t` modulo `3`.
-/

namespace EpRigidity
namespace MoCyc

/-- **Interpolation on `𝔽₃`.** -/
theorem interp3 (G : ZMod 3 → ZMod 3) (t : ZMod 3) :
    G t = G 0 + 2 * (G 1 - G 2) * t + 2 * (G 0 + G 1 + G 2) * t ^ 2 := by
  have key : ∀ a b c t : ZMod 3,
      (if t = 0 then a else if t = 1 then b else c) = a + 2 * (b - c) * t + 2 * (a + b + c) * t ^ 2 := by
    decide
  have hG : G t = if t = 0 then G 0 else if t = 1 then G 1 else G 2 := by
    fin_cases t <;> rfl
  rw [hG, key]

theorem rep3_cast (t : ZMod 3) : ((rep3 t : ℤ) : ZMod 3) = t := by
  revert t
  decide

/-- **The affine collapse (Step 1 of the proof of Theorem 3.44).** -/
theorem affine_collapse {J L : Type*} [Fintype J] [Fintype L] [DecidableEq L]
    (a γ₀ γ₁ γ₂ c : J → ZMod 3) (d : J → L → ZMod 3)
    (horth : ∀ ρ σ, ρ ≠ σ → ∑ j, a j * γ₂ j * d j ρ * d j σ = 0)
    (z : L → ZMod 3) (hz : ∀ ρ, z ρ * z ρ = z ρ) :
    ∑ j, a j * (γ₀ j + γ₁ j * (c j + ∑ ρ, z ρ * d j ρ) + γ₂ j * (c j + ∑ ρ, z ρ * d j ρ) ^ 2) =
      ∑ j, a j * (γ₀ j + γ₁ j * c j + γ₂ j * c j ^ 2) +
        ∑ ρ, (∑ j, a j * (γ₁ j * d j ρ + 2 * γ₂ j * c j * d j ρ + γ₂ j * d j ρ ^ 2)) * z ρ := by
  have hdouble : ∀ j, (∑ ρ, z ρ * d j ρ) ^ 2 = ∑ ρ, ∑ σ, z ρ * z σ * (d j ρ * d j σ) := by
    intro j
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring
  have hcross : ∑ j, a j * γ₂ j * ∑ ρ, ∑ σ, z ρ * z σ * (d j ρ * d j σ) =
      ∑ ρ, (∑ j, a j * γ₂ j * d j ρ ^ 2) * z ρ := by
    have e1 : ∑ j, a j * γ₂ j * ∑ ρ, ∑ σ, z ρ * z σ * (d j ρ * d j σ) =
        ∑ j, ∑ ρ, ∑ σ, z ρ * z σ * (a j * γ₂ j * d j ρ * d j σ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => by ring
    have e2 : ∑ j, ∑ ρ, ∑ σ, z ρ * z σ * (a j * γ₂ j * d j ρ * d j σ) =
        ∑ ρ, ∑ σ, ∑ j, z ρ * z σ * (a j * γ₂ j * d j ρ * d j σ) := by
      calc ∑ j, ∑ ρ, ∑ σ, z ρ * z σ * (a j * γ₂ j * d j ρ * d j σ)
          = ∑ ρ, ∑ j, ∑ σ, z ρ * z σ * (a j * γ₂ j * d j ρ * d j σ) := Finset.sum_comm
        _ = ∑ ρ, ∑ σ, ∑ j, z ρ * z σ * (a j * γ₂ j * d j ρ * d j σ) :=
          Finset.sum_congr rfl fun ρ _ => Finset.sum_comm
    have e3 : ∀ ρ σ, ∑ j, z ρ * z σ * (a j * γ₂ j * d j ρ * d j σ) =
        z ρ * z σ * ∑ j, a j * γ₂ j * d j ρ * d j σ := fun ρ σ => (Finset.mul_sum _ _ _).symm
    rw [e1, e2]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.sum_eq_single ρ]
    · rw [e3, hz ρ, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    · intro σ _ hσ
      rw [e3, horth ρ σ (Ne.symm hσ), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ ρ) h
  have hlin : ∀ j, ∑ ρ, a j * (γ₁ j * d j ρ + 2 * γ₂ j * c j * d j ρ) * z ρ =
      a j * (γ₁ j + 2 * γ₂ j * c j) * ∑ ρ, z ρ * d j ρ := by
    intro j
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ρ _ => by ring
  have hexp : ∀ j, a j * (γ₀ j + γ₁ j * (c j + ∑ ρ, z ρ * d j ρ) +
      γ₂ j * (c j + ∑ ρ, z ρ * d j ρ) ^ 2) =
      a j * (γ₀ j + γ₁ j * c j + γ₂ j * c j ^ 2) +
        ∑ ρ, a j * (γ₁ j * d j ρ + 2 * γ₂ j * c j * d j ρ) * z ρ +
        a j * γ₂ j * ∑ ρ, ∑ σ, z ρ * z σ * (d j ρ * d j σ) := by
    intro j
    rw [hlin j, ← hdouble j]
    ring
  have hswap : ∑ j, ∑ ρ, a j * (γ₁ j * d j ρ + 2 * γ₂ j * c j * d j ρ) * z ρ =
      ∑ ρ, (∑ j, a j * (γ₁ j * d j ρ + 2 * γ₂ j * c j * d j ρ)) * z ρ := by
    calc ∑ j, ∑ ρ, a j * (γ₁ j * d j ρ + 2 * γ₂ j * c j * d j ρ) * z ρ
        = ∑ ρ, ∑ j, a j * (γ₁ j * d j ρ + 2 * γ₂ j * c j * d j ρ) * z ρ := Finset.sum_comm
      _ = ∑ ρ, (∑ j, a j * (γ₁ j * d j ρ + 2 * γ₂ j * c j * d j ρ)) * z ρ :=
        Finset.sum_congr rfl fun ρ _ => (Finset.sum_mul _ _ _).symm
  rw [Finset.sum_congr rfl fun j _ => hexp j, Finset.sum_add_distrib, Finset.sum_add_distrib,
    hswap, hcross, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [← add_mul, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-- `r₀(a) = a + 1 mod 3`, the residue at which the parities along `a, a+1, a+2` break. -/
def r0 (a₀ : ZMod 6) : ZMod 3 := ZMod.cast (a₀ + 1)

/-- **Step 0.** `S mod 6 ∈ {a, a+1, a+2}` if and only if `S + [S ≡ r₀ (mod 3)] ≡ a (mod 2)`. -/
theorem cyclic_iff (S : ℤ) (a₀ : ZMod 6) :
    ((S : ZMod 6) = a₀ ∨ (S : ZMod 6) = a₀ + 1 ∨ (S : ZMod 6) = a₀ + 2) ↔
      (S : ZMod 2) + (if (S : ZMod 3) = r0 a₀ then 1 else 0) = ZMod.cast a₀ := by
  have h2 : (S : ZMod 2) = ZMod.cast (S : ZMod 6) := (ZMod.cast_intCast (by norm_num) S).symm
  have h3 : (S : ZMod 3) = ZMod.cast (S : ZMod 6) := (ZMod.cast_intCast (by norm_num) S).symm
  rw [h2, h3]
  generalize (S : ZMod 6) = t
  unfold r0
  revert t a₀
  decide

end MoCyc
end EpRigidity
