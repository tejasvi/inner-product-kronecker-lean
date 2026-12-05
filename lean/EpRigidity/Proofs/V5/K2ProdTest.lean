import EpRigidity.Statements.S5K2
import EpRigidity.Proofs.V5.K2BlockTest

/-!
# The list test at a common height

For all large `m`, every `j` with `0.98 m ≤ j ≤ m`, `φ₁, …, φ_j ∉ {0, 1}`, `W = M_{φ₁} ⊗ ⋯ ⊗ M_{φ_j}`
and `n = 2^j`: every linear map `Q` on the vector leg of rank at least `(1 − 2^{−100}) n` satisfies
`V₋(Q [I_n W]) ≥ 1.8 n`, where `V₋` is the list value at the common height `3/√m`
(`K2Block.lemTest_common`).
-/

namespace EpRigidity

/-- **Lemma 5.19** (list test at a common height). -/
theorem unb_lem_K2test_holds : unb_lem_K2test :=
  K2Block.lemTest_common

end EpRigidity
