import EpRigidity.HypothesesV3

/-!
# Named premises for [82, Lemma 3.2]: two lemmas of OpenAI's Lean, in the package's language

`BB_F_L32` (module `EpRigidity.HypothesesV3`) is [82, Lemma 3.2] for blocks of arbitrary sizes. OpenAI's
Lean library (openai/math, commit `92b516ef8e2abf66c3db7aa31438d3010bc7956f`) proves the lemma for blocks of
one common shape (`sparse_border_block_quotients`, `lean/OAI/LinearAlgebra/FiniteFourier/
BatchedBlockQuotient.lean:48-58`) from two components. The two named premises below state these components for
the list value `V₋` of a family `F` of spectral points, at the heights `L = 3/√m` that `BB_F_L32` uses:

* `OAI_L32_row`: OpenAI's `exists_row_quotient_of_sparse_border` (`lean/OAI/LinearAlgebra/FiniteFourier/
  BatchedBorderQuotient.lean:132-140`), a row quotient of one matrix of any shape. This is the case of one
  block of `sparse_border_block_quotients`.
* `OAI_L32_split`: OpenAI's `exists_diagonal_list_quotients` (`lean/OAI/LinearAlgebra/FiniteFourier/
  BatchedBlockQuotient.lean:19-22`), which splits a row quotient of a block-diagonal matrix with blocks of one
  shape into one quotient for each block.

Translation, from reading OpenAI's library as text:
- OpenAI's `affineZariskiClosure` of `matrixPoint '' rankSparseLocus R C K r T` is our
  `matZariskiClosure (RankSparse r t)` (the same polynomial condition; `matrixEntryCount = nnz`).
- OpenAI's `listValue φ` for the spectral point `φ` at the triangle `T₋ = {O, A, A'}` is our `F.Vminus L`
  (`PricesListsAt` at `(O, A, A')` with `δ = triSemi L`; the exponent `dist A A' / δ` is
  `L / triSemi L`).
- OpenAI's row lemma assumes `[Nonempty R]`, which follows from `r < card R`. It also assumes `[IsAlgClosed K]`,
  a spectral placement-price function `P` with the flat law `hflat` (`P.diagonal s = meanWidth s hs`),
  `PricesListsAt P φ x a b δ` at `(x, a, b) = (O, A, A')`, `0 < δ`, `dist a b ≤ δ` and `0 ≤ T`. These are
  conditions on the field and on the family, not on the matrices: `OAI_L32_row F` is asserted (inside
  `EpRigidity.F82.OAI_ListPrices`) only over algebraically closed fields, for the family of a flat plane, where
  they hold; the budget `T = t` is a natural number.
- OpenAI's splitting lemma assumes only `[Infinite K]` and a normalized spectral point `φ`. Algebraically closed
  fields are infinite.
- The assumption `J ≥ 1` (`[Nonempty (Fin J)]`) belongs only to OpenAI's packaged lemma `sparse_border_block_quotients`, not to either
  component.

OpenAI's library was read as text only; nothing in it was built or run.
-/

open Matrix

namespace EpRigidity
namespace F82

variable {k : Type} [Field k]

/-- **OpenAI's row quotient of a sparse border** (`exists_row_quotient_of_sparse_border`, openai/math at
`92b516ef8e2abf66c3db7aa31438d3010bc7956f`, `lean/OAI/LinearAlgebra/FiniteFourier/
BatchedBorderQuotient.lean:132-140`), for the list value `V₋` of `F` at `L = 3/√m`: if a matrix `M` with
`h` rows lies in the Zariski closure of the sums of a matrix of rank at most `r < h` and a matrix with at
most `t` nonzero entries, there is an `h × h` matrix `Q` with `h ≤ rank Q + r` and
`V₋(Q M) ≤ h (t/h)^p`, `p = L / δ(T₋)`. -/
def OAI_L32_row (F : ListFamily k) : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    ∀ (R C : Type) [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
      (M : Matrix R C k) (r t : ℕ), r < Fintype.card R →
      M ∈ matZariskiClosure (RankSparse r t) →
      ∃ Q : Matrix R R k, Fintype.card R ≤ Q.rank + r ∧
        F.Vminus (3 / Real.sqrt m) (Q * M) ≤
          (Fintype.card R : ℝ) * ((t : ℝ) / Fintype.card R) ^
            (3 / Real.sqrt m / triSemi (3 / Real.sqrt m))

/-- **OpenAI's splitting of a row quotient into blocks** (`exists_diagonal_list_quotients`, openai/math at
`92b516ef8e2abf66c3db7aa31438d3010bc7956f`, `lean/OAI/LinearAlgebra/FiniteFourier/
BatchedBlockQuotient.lean:19-22`), for the list value `V₋` of `F` at `L = 3/√m`: for blocks `U i` of one
shape `R × C` and any matrix `Q` on the rows of `blockDiagonal U`, there are `R × R` matrices `D i` with
`∑ rank (D i) = rank Q` and `∑ V₋(D i U i) ≤ V₋(Q · blockDiagonal U)`. -/
def OAI_L32_split (F : ListFamily k) : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    ∀ (J : ℕ) (R C : Type) [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
      (U : Fin J → Matrix R C k) (Q : Matrix (R × Fin J) (R × Fin J) k),
      ∃ D : Fin J → Matrix R R k, (∑ i, (D i).rank) = Q.rank ∧
        ∑ i, F.Vminus (3 / Real.sqrt m) (D i * U i) ≤
          F.Vminus (3 / Real.sqrt m) (Q * Matrix.blockDiagonal U)

end F82
end EpRigidity
