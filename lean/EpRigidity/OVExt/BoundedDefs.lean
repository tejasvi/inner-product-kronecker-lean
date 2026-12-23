import EpRigidity.OVExt.Sec6Defs

/-!
# Statements: Section 6.7, "Bounded weights", of arXiv:2612.00720v7

"If every threshold gate has integer weights of absolute value at most `w`, then its matrix has at
most `2kw+1` distinct rows, hence rank at most `2kw+1`. Then Lemma 6.5(a) bounds the rank of the
matrix of a degree-`D` polynomial of `s` such gates by `((s+1)(2kw+1))^D`. The matrices `H_k` (in
characteristic `≠ 2`) and `R_k` (in every characteristic) have full rank `N`, which gives
exponential lower bounds directly. [...] a single threshold gate with arbitrary weights can have
full rank, for example `[∑_i 2^i x_i ≥ ∑_i 2^i y_i]`."

`sec67_bounded` states these claims over every field (also for `k = 0`; the paper assumes `k ≥ 1`
throughout Section 6); the lower bounds are stated as
`N ≤ ((s+1)(2kw+1))^D` for polynomials of degree at most `D` in `s` such gates that compute `BIP_k`,
or `IP⊕_k` in characteristic different from `2`. They need no hypothesis.
-/

namespace EpRigidity

namespace OVExt

open Classical

/-- The weights `a`, `b` of a threshold gate are integers of absolute value at most `w` (the
threshold `t` is arbitrary). -/
def BoundedWeights {k : ℕ} (L : AffForm k) (w : ℕ) : Prop :=
  (∀ i, ∃ z : ℤ, L.a i = z ∧ |z| ≤ w) ∧ ∀ i, ∃ z : ℤ, L.b i = z ∧ |z| ≤ w

/-- The threshold gate `[∑_i 2^i x_i ≥ ∑_i 2^i y_i]`. -/
def cmpGate (k : ℕ) : AffForm k :=
  ⟨fun i => 2 ^ (i : ℕ), fun i => -(2 ^ (i : ℕ)), 0⟩

/-- **Section 6.7, "Bounded weights"** (arXiv:2612.00720v7), over every field `F`:
(i) the matrix of a threshold gate whose weights are integers of absolute value at most `w` has at
most `2kw+1` distinct rows and rank at most `2kw+1`;
(ii) the matrix of a polynomial of degree at most `D` in `s` such gates has rank at most
`((s+1)(2kw+1))^D`;
(iii) `R_k`, and in characteristic different from `2` also `H_k`, have rank `N = 2^k`;
(iv) so a polynomial of degree at most `D` in `s` such gates that computes `BIP_k`, or `IP⊕_k` in
characteristic different from `2`, has `((s+1)(2kw+1))^D ≥ N`;
(v) the threshold gate `[∑_i 2^i x_i ≥ ∑_i 2^i y_i]` has rank `N`. -/
def sec67_bounded : Prop :=
  (∀ (F : Type) [Field F] (k w : ℕ) (L : AffForm k), BoundedWeights L w →
    (Finset.univ.image fun x => commMat F L.THR x).card ≤ 2 * (k * w) + 1 ∧
      (commMat F L.THR).rank ≤ 2 * (k * w) + 1) ∧
  (∀ (F : Type) [Field F] (k w s D : ℕ) (L : Fin s → AffForm k) (P : MvPolynomial (Fin s) F),
    (∀ j, BoundedWeights (L j) w) → P.totalDegree ≤ D →
      (Matrix.of fun x y =>
          MvPolynomial.eval (fun j => if (L j).THR x y then (1 : F) else 0) P).rank ≤
        ((s + 1) * (2 * (k * w) + 1)) ^ D) ∧
  (∀ (F : Type) [Field F] (k : ℕ),
    (disjMat F k).rank = 2 ^ k ∧ ((2 : F) ≠ 0 → (hadamardMat F k).rank = 2 ^ k)) ∧
  (∀ (F : Type) [Field F] (k w s D : ℕ) (L : Fin s → AffForm k) (P : MvPolynomial (Fin s) F),
    (∀ j, BoundedWeights (L j) w) → P.totalDegree ≤ D →
      ((∀ x y, (if IPb x y then (1 : F) else 0) =
          MvPolynomial.eval (fun j => if (L j).THR x y then (1 : F) else 0) P) →
        2 ^ k ≤ ((s + 1) * (2 * (k * w) + 1)) ^ D) ∧
      ((2 : F) ≠ 0 → (∀ x y, (if IP2b x y then (1 : F) else 0) =
          MvPolynomial.eval (fun j => if (L j).THR x y then (1 : F) else 0) P) →
        2 ^ k ≤ ((s + 1) * (2 * (k * w) + 1)) ^ D)) ∧
  (∀ (F : Type) [Field F] (k : ℕ), (commMat F (cmpGate k).THR).rank = 2 ^ k)

end OVExt

end EpRigidity
