import EpRigidity.Defs.Matrices

/-!
# The explicit `𝔽₂` matrices `B'_k` and `B_k` (paper §4, before Corollary 4.6)

`Q = [[0,1],[1,1]]` over `𝔽₂` (so `Q³ = I`) and the `0/1` matrices
`B'_k[(x,i),(y,j)] = (Q^{⟨x,y⟩})_{ij}` (`x, y ∈ {0,1}^k`, order `2^{k+1}`) and
`B_k[(g,i),(h,j)] = (Q^{⟨g,h⟩ mod 3})_{ij}` (`g, h ∈ (ℤ/3)^k`, order `2·3^k`), `i, j ∈ {0,1}`.
For `B_k` the exponent is the representative in `{0,1,2}` of `⟨g,h⟩ = ∑_l g_l h_l ∈ ℤ/3`.
-/

namespace EpRigidity

/-- `Q = [[0,1],[1,1]]` over `𝔽₂`. -/
def matQ : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 1, 1]

/-- `B'_k[(x,i),(y,j)] = (Q^{⟨x,y⟩})_{ij}` for `x, y ∈ {0,1}^k`. -/
def Bprime (k : ℕ) : Matrix (BVec k × Fin 2) (BVec k × Fin 2) (ZMod 2) :=
  Matrix.of fun a b => (matQ ^ ip a.1 b.1) a.2 b.2

/-- `B_k[(g,i),(h,j)] = (Q^{⟨g,h⟩ mod 3})_{ij}` for `g, h ∈ (ℤ/3)^k`. -/
def Bmat (k : ℕ) : Matrix ((Fin k → ZMod 3) × Fin 2) ((Fin k → ZMod 3) × Fin 2) (ZMod 2) :=
  Matrix.of fun a b => (matQ ^ (∑ l, a.1 l * b.1 l).val) a.2 b.2

end EpRigidity
