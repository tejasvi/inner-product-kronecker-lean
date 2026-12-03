import EpRigidity.Statements.S5Extra
import EpRigidity.Statements.PaperII

/-!
# Statement: Proposition 5.16 (subset convolution over rings in which `30` is a unit), operation count

The ring operations of the algorithm are counted as the gates of an arithmetic circuit over the
ring `R` (gates `u + v`, `u − v`, `u · v`, `c · u`, with variables and constants of `R` as operands,
as for Corollary 5.14), which computes every value of the subset convolution as a polynomial in the
`2 · 2^n` inputs. The uniformity of the circuits is not part of the statement. The zeta and Möbius
transforms use Theorem 5.9(b), which rests on the result of F named `BB_F7_two`.
-/

namespace EpRigidity

/-- The polynomial of an operand over a commutative ring, given the polynomials of the gates
computed so far. -/
noncomputable def asrcPolyR {R ι : Type*} [CommRing R] (vals : List (MvPolynomial ι R)) :
    ASrc R ι → MvPolynomial ι R
  | .var i => MvPolynomial.X i
  | .const c => MvPolynomial.C c
  | .gate j => vals.getD j 0

/-- The polynomial computed by a gate over a commutative ring. -/
noncomputable def agatePolyR {R ι : Type*} [CommRing R] (vals : List (MvPolynomial ι R)) :
    AGate R ι → MvPolynomial ι R
  | .add u v => asrcPolyR vals u + asrcPolyR vals v
  | .sub u v => asrcPolyR vals u - asrcPolyR vals v
  | .mul u v => asrcPolyR vals u * asrcPolyR vals v
  | .smul c u => MvPolynomial.C c * asrcPolyR vals u

/-- The polynomials of all gates over a commutative ring, computed left to right. -/
noncomputable def evalAGatesR {R ι : Type*} [CommRing R] :
    List (MvPolynomial ι R) → List (AGate R ι) → List (MvPolynomial ι R)
  | vals, [] => vals
  | vals, g :: gs => evalAGatesR (vals ++ [agatePolyR vals g]) gs

/-- **Proposition 5.16** (rings in which `30` is a unit), the operation count. Assume `BB_F7_two`
(used through Theorem 5.9(b)). For every `ε > 0` there is `C` such that for every commutative ring
`R` in which `30` is a unit and every `n`, some well-formed arithmetic circuit over `R` with at most
`C · 2^n (1 + n)^{3/2 + ε}` gates computes, for every `S ⊆ [n]`, the value
`(f ∗ g)(S) = ∑_{T ⊆ S} f(T) g(S ∖ T)` as a polynomial in the inputs `f(T) = X (inl T)` and
`g(U) = X (inr U)`. -/
def unb_prop_sc_ops : Prop :=
  BB_F7_two → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (R : Type) [CommRing R], IsUnit (30 : R) → ∀ n : ℕ,
    ∃ gates : List (AGate R (BVec n ⊕ BVec n)),
      (∀ (j : ℕ) (h : j < gates.length), (gates[j]'h).Valid j) ∧
      (gates.length : ℝ) ≤ C * 2 ^ n * (1 + n : ℝ) ^ (3 / 2 + ε) ∧
      ∀ S : BVec n, ∃ j < gates.length,
        (evalAGatesR [] gates).getD j 0 =
          subsetConv (fun T => (MvPolynomial.X (Sum.inl T) : MvPolynomial (BVec n ⊕ BVec n) R))
            (fun U => MvPolynomial.X (Sum.inr U)) S

end EpRigidity
