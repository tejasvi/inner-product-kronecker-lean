import EpRigidity.Proofs.V4.BCLower
import EpRigidity.Proofs.V4.BCNum
import EpRigidity.Proofs.V4.BCSubdet
import EpRigidity.Proofs.V4.BCYates

/-!
# Remark 5.6 (bounded coefficients)

Assembly of the eight parts of the statement:
1. the lower bound `log₂ φ · k C(k−1, ⌊(k−1)/2⌋) − 2^k/2` for circuits with scalars of modulus at
   most `1` computing `Z_k`, `Z_k^{−1}`, `Z_kᵀ` or `R_k`;
2. its comparison with `0.245 · 2^k √k − 2^k/2`;
3. the limit constant `log₂ φ/√(2π) ∈ [0.2769, 0.2770)`;
4. the volume bound `∑_{i<r} log₂ σᵢ(A) − N/2 ≤ s`;
5. the characteristic polynomial of `Mᵀ M`;
6. the binomial identity and inequality;
7. `|det| ≤ ∏_{σᵢ > 1} σᵢ` for square submatrices;
8. Yates's algorithm with `k 2^{k−1}` gates and scalars `±1`.
-/

namespace EpRigidity

open BC

theorem unb_rem_bc_holds : unb_rem_bc := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro 𝕜 _ k M hM C hC hB hA
    exact lower_bound 𝕜 k M hM C hC hB hA
  · exact bc_numeric_bound
  · exact bc_limit
  · intro 𝕜 _ n _ _ A C hC hB hA r
    exact volume_bound A C hC hB hA r
  · intro k M hM
    exact charpoly_gram_grouped k M hM
  · intro k hk
    exact ⟨sum_filter_choose_eq k hk, two_pow_mul_sqrt_le k hk⟩
  · intro k M hM m f g _ hg
    have h := norm_det_submatrix_le M f g hg
    rw [Real.norm_eq_abs, card_BVec] at h
    exact h
  · intro 𝕜 _ k M hM
    exact yates_remBCMat 𝕜 k M hM

end EpRigidity
