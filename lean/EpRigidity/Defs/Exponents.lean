import Mathlib

/-!
# Exponents

`e(λ) = (λ + √(1+λ²))/(1+λ)`, `q(λ) = λ/(1+λ)`, `E_d = e(1/(d-1)) = (1 + √((d-1)²+1))/d`,
`γ = E₂ - 1 = (√2 - 1)/2`, `γ₄ = E₄ - 1 = (√10 - 3)/4`.
-/

namespace EpRigidity

/-- `e(λ) = (λ + √(1+λ²))/(1+λ)`: the normalized maximal rectangle exponent at height `λ`,
width `1`. -/
noncomputable def eRect (t : ℝ) : ℝ := (t + Real.sqrt (1 + t ^ 2)) / (1 + t)

/-- `q(λ) = λ/(1+λ)`: the exponent of a wire on a vertical side of the rectangle. -/
noncomputable def qRect (t : ℝ) : ℝ := t / (1 + t)

/-- `E_d = (1 + √((d-1)² + 1))/d`. -/
noncomputable def Ed (d : ℕ) : ℝ := (1 + Real.sqrt (((d : ℝ) - 1) ^ 2 + 1)) / d

/-- `γ = E₂ - 1 = (√2 - 1)/2 = 0.20710…`. -/
noncomputable def gam2 : ℝ := (Real.sqrt 2 - 1) / 2

/-- `γ₄ = E₄ - 1 = (√10 - 3)/4 = 0.04057…`. -/
noncomputable def gam4 : ℝ := (Real.sqrt 10 - 3) / 4

end EpRigidity
