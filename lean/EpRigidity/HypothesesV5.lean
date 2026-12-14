import EpRigidity.Defs.Monomial
import EpRigidity.Defs.TwoPhase

/-!
# Section 5.7: Lemma 5.18 (density), its conclusion as a `Prop`

* `unb_lem_K2dense`: the conclusion of Lemma 5.18 (density) of Section 5.7. It is a result of the
  paper itself, not of a cited preprint. It is stated here and is an explicit premise of the
  statements `unb_thm_K2`, `unb_cor_K2mixed` and `unb_rem_K2monomial` of Section 5.7. It is
  **proved** as `unb_lem_K2dense_holds` in `EpRigidity.K2Dense.Dense`. That proof avoids the linear
  algebraic groups of the paper's proof: it combines a Jacobian criterion for polynomial maps with a
  first-order form of the paper's dimension count. So the three statements also hold without this
  premise (`unb_thm_K2_F`, `unb_cor_K2mixed_F`, `unb_rem_K2monomial_F` in
  `EpRigidity.K2Dense.Statements`). The paper's dimension estimate
  `dim F_{r+1} ≥ min(dim F_r + 1, q²)`, from which the conclusion follows, and the sharpness remark
  for transvections are not formalized.
-/

open Matrix

namespace EpRigidity

/-- **Lemma 5.18** (density), its conclusion. Let `𝕜` be algebraically closed, `q ≥ 2` and
`A ∈ GL_q(𝕜)` nonmonomial. Then the Zariski closure of `(N_q A N_q)^r` is `𝕜^{q×q}` for every
`r ≥ q² − q`. Proved: `unb_lem_K2dense_holds` (`EpRigidity.K2Dense.Dense`). -/
def unb_lem_K2dense : Prop :=
  ∀ (𝕜 : Type) [Field 𝕜] [IsAlgClosed 𝕜] (q : ℕ) (A : Matrix (Fin q) (Fin q) 𝕜),
    2 ≤ q → A.det ≠ 0 → ¬ IsMonomialMat A → ∀ r : ℕ, q ^ 2 - q ≤ r →
      matZariskiClosure (monoWords A r) = Set.univ

end EpRigidity
