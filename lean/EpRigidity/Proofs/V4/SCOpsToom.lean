import EpRigidity.Proofs.V4.SCOpsEval

/-!
# Toom-3 multiplication of polynomials by an arithmetic circuit

Let `2` and `3` be units of `R`, with inverses `u₂` and `u₃`. For polynomials `A`, `B` in `z` with
coefficients in `MvPolynomial κ R`, of length `3^k` and given by vectors of operands `a`, `b`,
`toom u₂ u₃ k o a b` is a list of gates (placed at position `o`) together with a vector of operands of
length `2 · 3^k` representing `A B` (`toom_spec`). It has `toomLen k ≤ 31 · 5^k` gates
(`length_toom`, `toomLen_le`).

The recursion is the Toom–Cook method with the points `0, 1, −1, −2, ∞` and Bodrato's interpolation
sequence. With `t = 3^k` write `A = a₀ + a₁ z^t + a₂ z^{2t}` and `B = b₀ + b₁ z^t + b₂ z^{2t}`, with parts
of length `t`, and `A(x) = a₀ + a₁ x + a₂ x²`.
* `A(1) = a₀ + a₂ + a₁`, `A(−1) = a₀ + a₂ − a₁`, `A(−2) = 2(A(−1) + a₂) − a₀`: six layers of `t` gates,
  and the same for `B`.
* The five products `v₀ = a₀ b₀`, `v₁ = A(1) B(1)`, `v₋₁ = A(−1) B(−1)`, `v₋₂ = A(−2) B(−2)` and
  `v_∞ = a₂ b₂`, by recursion.
* If `A(x) B(x) = r₀ + r₁ x + r₂ x² + r₃ x³ + r₄ x⁴`, then `r₃' = (v₋₂ − v₁)/3`, `r₁' = (v₁ − v₋₁)/2`,
  `r₂' = v₋₁ − v₀`, `r₃ = (r₂' − r₃')/2 + 2 v_∞`, `r₂ = r₂' + r₁' − v_∞` and `r₁ = r₁' − r₃`: twelve layers
  of `2t` gates; division by `2` and `3` is multiplication by `u₂` and `u₃`.
* `A B = r₀ + r₁ z^t + r₂ z^{2t} + r₃ z^{3t} + r₄ z^{4t}`: four layers of `6t` gates.

Hence `toomLen (k + 1) = 60 · 3^k + 5 · toomLen k`.
-/

open Polynomial

namespace EpRigidity

namespace SCOps

variable {R κ : Type*} [CommRing R]

/-! ## Evaluation at `1`, `−1`, `−2` -/

/-- Six layers of `t` gates at `o`: `a₀ + a₂`, `A(1)`, `A(−1)`, `A(−1) + a₂`, `2(A(−1) + a₂)` and
`A(−2)`. -/
def evalLayers (t o : ℕ) (a0 a1 a2 : ℕ → ASrc R κ) : List (AGate R κ) :=
  layer t (fun i => .add (a0 i) (a2 i)) ++
  (layer t (fun i => .add (outV o t i) (a1 i)) ++
  (layer t (fun i => .sub (outV o t i) (a1 i)) ++
  (layer t (fun i => .add (outV (o + 2 * t) t i) (a2 i)) ++
  (layer t (fun i => .smul 2 (outV (o + 3 * t) t i)) ++
  layer t (fun i => .sub (outV (o + 4 * t) t i) (a0 i))))))

theorem length_evalLayers (t o : ℕ) (a0 a1 a2 : ℕ → ASrc R κ) :
    (evalLayers t o a0 a1 a2).length = 6 * t := by
  simp only [evalLayers, List.length_append, length_layer]
  ring

theorem evalLayers_valid {t o : ℕ} {a0 a1 a2 : ℕ → ASrc R κ} (h0 : VValid o a0)
    (h1 : VValid o a1) (h2 : VValid o a2) : BValid o (evalLayers t o a0 a1 a2) := by
  unfold evalLayers
  refine BValid.append' (o' := o + t) (bvalid_add h0 h2) ?_ (by simp)
  refine BValid.append' (o' := o + 2 * t) (bvalid_add (vvalid_outV o t) (h1.mono (by omega))) ?_
    (by simp; omega)
  refine BValid.append' (o' := o + 3 * t)
    (bvalid_sub ((vvalid_outV o t).mono (by omega)) (h1.mono (by omega))) ?_ (by simp; omega)
  refine BValid.append' (o' := o + 4 * t)
    (bvalid_add ((vvalid_outV (o + 2 * t) t).mono (by omega)) (h2.mono (by omega))) ?_
    (by simp; omega)
  refine BValid.append' (o' := o + 5 * t)
    (bvalid_smul ((vvalid_outV (o + 3 * t) t).mono (by omega))) ?_ (by simp; omega)
  exact bvalid_sub ((vvalid_outV (o + 4 * t) t).mono (by omega)) (h0.mono (by omega))

theorem evalLayers_spec {G : List (AGate R κ)} (hG : WFg G) {t o : ℕ} {a0 a1 a2 : ℕ → ASrc R κ}
    {p0 p1 p2 : (MvPolynomial κ R)[X]} (hpl : Placed G o (evalLayers t o a0 a1 a2))
    (h0 : VRep (evalAGatesR [] G) t a0 p0) (h1 : VRep (evalAGatesR [] G) t a1 p1)
    (h2 : VRep (evalAGatesR [] G) t a2 p2) :
    VRep (evalAGatesR [] G) t (outV (o + t) t) (p0 + p1 + p2) ∧
      VRep (evalAGatesR [] G) t (outV (o + 2 * t) t) (p0 - p1 + p2) ∧
      VRep (evalAGatesR [] G) t (outV (o + 5 * t) t) (p0 - 2 * p1 + 4 * p2) := by
  unfold evalLayers at hpl
  have q1 := hpl.right' (o' := o + t) (by simp)
  have q2 := q1.right' (o' := o + 2 * t) (by simp; omega)
  have q3 := q2.right' (o' := o + 3 * t) (by simp; omega)
  have q4 := q3.right' (o' := o + 4 * t) (by simp; omega)
  have q5 := q4.right' (o' := o + 5 * t) (by simp; omega)
  have e1 := vrep_add hG hpl.left h0 h2
  have e2 := vrep_add hG q1.left e1 h1
  have e3 := vrep_sub hG q2.left e1 h1
  have e4 := vrep_add hG q3.left e3 h2
  have e5 := vrep_smul hG q4.left e4
  have e6 := vrep_sub hG q5 e5 h0
  refine ⟨e2.congr (by ring), e3.congr (by ring), e6.congr ?_⟩
  rw [map_ofNat, map_ofNat]
  ring

/-! ## Interpolation -/

/-- Twelve layers of `N` gates at `o` (Bodrato's sequence); the outputs of layers `11`, `10`, `8`
are `r₁`, `r₂`, `r₃`. -/
def interpLayers (u2 u3 : R) (N o : ℕ) (v0 v1 vm1 vm2 vinf : ℕ → ASrc R κ) : List (AGate R κ) :=
  layer N (fun i => .sub (vm2 i) (v1 i)) ++
  (layer N (fun i => .smul u3 (outV o N i)) ++
  (layer N (fun i => .sub (v1 i) (vm1 i)) ++
  (layer N (fun i => .smul u2 (outV (o + 2 * N) N i)) ++
  (layer N (fun i => .sub (vm1 i) (v0 i)) ++
  (layer N (fun i => .sub (outV (o + 4 * N) N i) (outV (o + N) N i)) ++
  (layer N (fun i => .smul u2 (outV (o + 5 * N) N i)) ++
  (layer N (fun i => .smul 2 (vinf i)) ++
  (layer N (fun i => .add (outV (o + 6 * N) N i) (outV (o + 7 * N) N i)) ++
  (layer N (fun i => .add (outV (o + 4 * N) N i) (outV (o + 3 * N) N i)) ++
  (layer N (fun i => .sub (outV (o + 9 * N) N i) (vinf i)) ++
  layer N (fun i => .sub (outV (o + 3 * N) N i) (outV (o + 8 * N) N i))))))))))))

theorem length_interpLayers (u2 u3 : R) (N o : ℕ) (v0 v1 vm1 vm2 vinf : ℕ → ASrc R κ) :
    (interpLayers u2 u3 N o v0 v1 vm1 vm2 vinf).length = 12 * N := by
  simp only [interpLayers, List.length_append, length_layer]
  ring

theorem interpLayers_valid {u2 u3 : R} {N o : ℕ} {v0 v1 vm1 vm2 vinf : ℕ → ASrc R κ}
    (h0 : VValid o v0) (h1 : VValid o v1) (hm1 : VValid o vm1) (hm2 : VValid o vm2)
    (hinf : VValid o vinf) : BValid o (interpLayers u2 u3 N o v0 v1 vm1 vm2 vinf) := by
  unfold interpLayers
  refine BValid.append' (o' := o + N) (bvalid_sub hm2 h1) ?_ (by simp)
  refine BValid.append' (o' := o + 2 * N) (bvalid_smul (vvalid_outV o N)) ?_ (by simp; omega)
  refine BValid.append' (o' := o + 3 * N) (bvalid_sub (h1.mono (by omega)) (hm1.mono (by omega)))
    ?_ (by simp; omega)
  refine BValid.append' (o' := o + 4 * N) (bvalid_smul ((vvalid_outV _ N).mono (by omega))) ?_
    (by simp; omega)
  refine BValid.append' (o' := o + 5 * N) (bvalid_sub (hm1.mono (by omega)) (h0.mono (by omega)))
    ?_ (by simp; omega)
  refine BValid.append' (o' := o + 6 * N)
    (bvalid_sub ((vvalid_outV _ N).mono (by omega)) ((vvalid_outV _ N).mono (by omega))) ?_
    (by simp; omega)
  refine BValid.append' (o' := o + 7 * N) (bvalid_smul ((vvalid_outV _ N).mono (by omega))) ?_
    (by simp; omega)
  refine BValid.append' (o' := o + 8 * N) (bvalid_smul (hinf.mono (by omega))) ?_
    (by simp; omega)
  refine BValid.append' (o' := o + 9 * N)
    (bvalid_add ((vvalid_outV _ N).mono (by omega)) ((vvalid_outV _ N).mono (by omega))) ?_
    (by simp; omega)
  refine BValid.append' (o' := o + 10 * N)
    (bvalid_add ((vvalid_outV _ N).mono (by omega)) ((vvalid_outV _ N).mono (by omega))) ?_
    (by simp; omega)
  refine BValid.append' (o' := o + 11 * N)
    (bvalid_sub ((vvalid_outV _ N).mono (by omega)) (hinf.mono (by omega))) ?_
    (by simp; omega)
  exact bvalid_sub ((vvalid_outV _ N).mono (by omega)) ((vvalid_outV _ N).mono (by omega))

theorem interpLayers_spec {u2 u3 : R} (h2 : 2 * u2 = 1) (h3 : 3 * u3 = 1)
    {G : List (AGate R κ)} (hG : WFg G) {N o : ℕ} {v0 v1 vm1 vm2 vinf : ℕ → ASrc R κ}
    {r0 r1 r2 r3 r4 : (MvPolynomial κ R)[X]}
    (hpl : Placed G o (interpLayers u2 u3 N o v0 v1 vm1 vm2 vinf))
    (h0 : VRep (evalAGatesR [] G) N v0 r0)
    (h1 : VRep (evalAGatesR [] G) N v1 (r0 + r1 + r2 + r3 + r4))
    (hm1 : VRep (evalAGatesR [] G) N vm1 (r0 - r1 + r2 - r3 + r4))
    (hm2 : VRep (evalAGatesR [] G) N vm2 (r0 - 2 * r1 + 4 * r2 - 8 * r3 + 16 * r4))
    (hinf : VRep (evalAGatesR [] G) N vinf r4) :
    VRep (evalAGatesR [] G) N (outV (o + 11 * N) N) r1 ∧
      VRep (evalAGatesR [] G) N (outV (o + 10 * N) N) r2 ∧
      VRep (evalAGatesR [] G) N (outV (o + 8 * N) N) r3 := by
  have c2 : Polynomial.C (MvPolynomial.C u2) * (2 : (MvPolynomial κ R)[X]) = 1 := by
    have e : (2 : (MvPolynomial κ R)[X]) = Polynomial.C (MvPolynomial.C 2) := by
      rw [map_ofNat, map_ofNat]
    rw [e, ← map_mul, ← map_mul, mul_comm, h2, map_one, map_one]
  have c3 : Polynomial.C (MvPolynomial.C u3) * (3 : (MvPolynomial κ R)[X]) = 1 := by
    have e : (3 : (MvPolynomial κ R)[X]) = Polynomial.C (MvPolynomial.C 3) := by
      rw [map_ofNat, map_ofNat]
    rw [e, ← map_mul, ← map_mul, mul_comm, h3, map_one, map_one]
  unfold interpLayers at hpl
  have q1 := hpl.right' (o' := o + N) (by simp)
  have q2 := q1.right' (o' := o + 2 * N) (by simp; omega)
  have q3 := q2.right' (o' := o + 3 * N) (by simp; omega)
  have q4 := q3.right' (o' := o + 4 * N) (by simp; omega)
  have q5 := q4.right' (o' := o + 5 * N) (by simp; omega)
  have q6 := q5.right' (o' := o + 6 * N) (by simp; omega)
  have q7 := q6.right' (o' := o + 7 * N) (by simp; omega)
  have q8 := q7.right' (o' := o + 8 * N) (by simp; omega)
  have q9 := q8.right' (o' := o + 9 * N) (by simp; omega)
  have q10 := q9.right' (o' := o + 10 * N) (by simp; omega)
  have q11 := q10.right' (o' := o + 11 * N) (by simp; omega)
  have e1 := (vrep_sub hG hpl.left hm2 h1).congr
    (show _ = 3 * (-r1 + r2 - 3 * r3 + 5 * r4) by ring)
  have e2 := (vrep_smul hG q1.left e1).congr
    (show _ = -r1 + r2 - 3 * r3 + 5 * r4 by rw [← mul_assoc, c3, one_mul])
  have e3 := (vrep_sub hG q2.left h1 hm1).congr (show _ = 2 * (r1 + r3) by ring)
  have e4 := (vrep_smul hG q3.left e3).congr (show _ = r1 + r3 by rw [← mul_assoc, c2, one_mul])
  have e5 := vrep_sub hG q4.left hm1 h0
  have e6 := (vrep_sub hG q5.left e5 e2).congr (show _ = 2 * (r3 - 2 * r4) by ring)
  have e7 := (vrep_smul hG q6.left e6).congr
    (show _ = r3 - 2 * r4 by rw [← mul_assoc, c2, one_mul])
  have e8 := (vrep_smul hG q7.left hinf).congr (show _ = 2 * r4 by rw [map_ofNat, map_ofNat])
  have e9 := (vrep_add hG q8.left e7 e8).congr (show _ = r3 by ring)
  have e10 := vrep_add hG q9.left e5 e4
  have e11 := (vrep_sub hG q10.left e10 hinf).congr (show _ = r2 by ring)
  have e12 := (vrep_sub hG q11 e4 e9).congr (show _ = r1 by ring)
  exact ⟨e12, e11, e9⟩

/-! ## Recombination -/

/-- Four layers of `6t` gates at `o`: `r₀ + r₁ z^t + r₂ z^{2t} + r₃ z^{3t} + r₄ z^{4t}`. -/
def recombLayers (t o : ℕ) (r0 r1 r2 r3 r4 : ℕ → ASrc R κ) : List (AGate R κ) :=
  layer (6 * t) (fun i => .add (r0 i) (shv t r1 i)) ++
  (layer (6 * t) (fun i => .add (outV o (6 * t) i) (shv (2 * t) r2 i)) ++
  (layer (6 * t) (fun i => .add (outV (o + 6 * t) (6 * t) i) (shv (3 * t) r3 i)) ++
  layer (6 * t) (fun i => .add (outV (o + 12 * t) (6 * t) i) (shv (4 * t) r4 i))))

theorem length_recombLayers (t o : ℕ) (r0 r1 r2 r3 r4 : ℕ → ASrc R κ) :
    (recombLayers t o r0 r1 r2 r3 r4).length = 24 * t := by
  simp only [recombLayers, List.length_append, length_layer]
  ring

theorem recombLayers_valid {t o : ℕ} {r0 r1 r2 r3 r4 : ℕ → ASrc R κ} (h0 : VValid o r0)
    (h1 : VValid o r1) (h2 : VValid o r2) (h3 : VValid o r3) (h4 : VValid o r4) :
    BValid o (recombLayers t o r0 r1 r2 r3 r4) := by
  unfold recombLayers
  refine BValid.append' (o' := o + 6 * t) (bvalid_add h0 (h1.shv t)) ?_ (by simp)
  refine BValid.append' (o' := o + 12 * t)
    (bvalid_add (vvalid_outV o (6 * t)) ((h2.shv _).mono (by omega))) ?_ (by simp; omega)
  refine BValid.append' (o' := o + 18 * t)
    (bvalid_add ((vvalid_outV _ _).mono (by omega)) ((h3.shv _).mono (by omega))) ?_
    (by simp; omega)
  exact bvalid_add ((vvalid_outV _ _).mono (by omega)) ((h4.shv _).mono (by omega))

theorem recombLayers_spec {G : List (AGate R κ)} (hG : WFg G) {t o : ℕ}
    {r0 r1 r2 r3 r4 : ℕ → ASrc R κ} {R0 R1 R2 R3 R4 : (MvPolynomial κ R)[X]}
    (hpl : Placed G o (recombLayers t o r0 r1 r2 r3 r4))
    (h0 : VRep (evalAGatesR [] G) (2 * t) r0 R0) (h1 : VRep (evalAGatesR [] G) (2 * t) r1 R1)
    (h2 : VRep (evalAGatesR [] G) (2 * t) r2 R2) (h3 : VRep (evalAGatesR [] G) (2 * t) r3 R3)
    (h4 : VRep (evalAGatesR [] G) (2 * t) r4 R4) :
    VRep (evalAGatesR [] G) (6 * t) (outV (o + 18 * t) (6 * t))
      (R0 + R1 * X ^ t + R2 * X ^ (2 * t) + R3 * X ^ (3 * t) + R4 * X ^ (4 * t)) := by
  unfold recombLayers at hpl
  have q1 := hpl.right' (o' := o + 6 * t) (by simp)
  have q2 := q1.right' (o' := o + 12 * t) (by simp; omega)
  have q3 := q2.right' (o' := o + 18 * t) (by simp; omega)
  have e1 := vrep_add hG hpl.left (h0.mono (by omega)) ((h1.shv t).mono (by omega))
  have e2 := vrep_add hG q1.left e1 ((h2.shv (2 * t)).mono (by omega))
  have e3 := vrep_add hG q2.left e2 ((h3.shv (3 * t)).mono (by omega))
  exact vrep_add hG q3 e3 ((h4.shv (4 * t)).mono (by omega))

/-! ## Toom-3 -/

/-- The number of gates of `toom` at level `k`. -/
def toomLen : ℕ → ℕ
  | 0 => 1
  | k + 1 => 60 * 3 ^ k + 5 * toomLen k

theorem toomLen_add (k : ℕ) : toomLen k + 30 * 3 ^ k = 31 * 5 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [toomLen, pow_succ]
    omega

theorem toomLen_le (k : ℕ) : toomLen k ≤ 31 * 5 ^ k := by
  have := toomLen_add k
  omega

/-- Toom-3 at level `k`, placed at `o`, for operand vectors `a`, `b` of length `3^k`: the gates and
the output vector (of length `2 · 3^k`). -/
def toom (u2 u3 : R) :
    ℕ → ℕ → (ℕ → ASrc R κ) → (ℕ → ASrc R κ) → List (AGate R κ) × (ℕ → ASrc R κ)
  | 0, o, a, b => (layer 1 fun i => .mul (a i) (b i), outV o 1)
  | k + 1, o, a, b =>
    let t := 3 ^ k
    let L := toomLen k
    let o1 := o + 12 * t
    let o6 := o1 + 5 * L
    let P0 := toom u2 u3 k o1 (part t 0 a) (part t 0 b)
    let P1 := toom u2 u3 k (o1 + L) (outV (o + t) t) (outV (o + 6 * t + t) t)
    let P2 := toom u2 u3 k (o1 + 2 * L) (outV (o + 2 * t) t) (outV (o + 6 * t + 2 * t) t)
    let P3 := toom u2 u3 k (o1 + 3 * L) (outV (o + 5 * t) t) (outV (o + 6 * t + 5 * t) t)
    let P4 := toom u2 u3 k (o1 + 4 * L) (part t 2 a) (part t 2 b)
    (evalLayers t o (part t 0 a) (part t 1 a) (part t 2 a) ++
      (evalLayers t (o + 6 * t) (part t 0 b) (part t 1 b) (part t 2 b) ++
      (P0.1 ++ (P1.1 ++ (P2.1 ++ (P3.1 ++ (P4.1 ++
      (interpLayers u2 u3 (2 * t) o6 P0.2 P1.2 P2.2 P3.2 P4.2 ++
      recombLayers t (o6 + 12 * (2 * t)) P0.2 (outV (o6 + 11 * (2 * t)) (2 * t))
        (outV (o6 + 10 * (2 * t)) (2 * t)) (outV (o6 + 8 * (2 * t)) (2 * t)) P4.2))))))),
      outV (o6 + 12 * (2 * t) + 18 * t) (6 * t))

theorem length_toom (u2 u3 : R) : ∀ (k o : ℕ) (a b : ℕ → ASrc R κ),
    (toom u2 u3 k o a b).1.length = toomLen k
  | 0, o, a, b => by simp [toom, toomLen]
  | k + 1, o, a, b => by
    simp only [toom, List.length_append, length_evalLayers, length_interpLayers,
      length_recombLayers, length_toom u2 u3 k, toomLen]
    ring

theorem toom_valid (u2 u3 : R) : ∀ (k o : ℕ) (a b : ℕ → ASrc R κ), VValid o a → VValid o b →
    BValid o (toom u2 u3 k o a b).1 ∧ VValid (o + toomLen k) (toom u2 u3 k o a b).2
  | 0, o, a, b, ha, hb => ⟨bvalid_mul ha hb, vvalid_outV o 1⟩
  | k + 1, o, a, b, ha, hb => by
    obtain ⟨b0, w0⟩ := toom_valid u2 u3 k (o + 12 * 3 ^ k) (part (3 ^ k) 0 a) (part (3 ^ k) 0 b)
      ((ha.part _ 0).mono (by omega)) ((hb.part _ 0).mono (by omega))
    obtain ⟨b1, w1⟩ := toom_valid u2 u3 k (o + 12 * 3 ^ k + toomLen k)
      (outV (o + 3 ^ k) (3 ^ k)) (outV (o + 6 * 3 ^ k + 3 ^ k) (3 ^ k))
      ((vvalid_outV _ _).mono (by omega)) ((vvalid_outV _ _).mono (by omega))
    obtain ⟨b2, w2⟩ := toom_valid u2 u3 k (o + 12 * 3 ^ k + 2 * toomLen k)
      (outV (o + 2 * 3 ^ k) (3 ^ k)) (outV (o + 6 * 3 ^ k + 2 * 3 ^ k) (3 ^ k))
      ((vvalid_outV _ _).mono (by omega)) ((vvalid_outV _ _).mono (by omega))
    obtain ⟨b3, w3⟩ := toom_valid u2 u3 k (o + 12 * 3 ^ k + 3 * toomLen k)
      (outV (o + 5 * 3 ^ k) (3 ^ k)) (outV (o + 6 * 3 ^ k + 5 * 3 ^ k) (3 ^ k))
      ((vvalid_outV _ _).mono (by omega)) ((vvalid_outV _ _).mono (by omega))
    obtain ⟨b4, w4⟩ := toom_valid u2 u3 k (o + 12 * 3 ^ k + 4 * toomLen k)
      (part (3 ^ k) 2 a) (part (3 ^ k) 2 b)
      ((ha.part _ 2).mono (by omega)) ((hb.part _ 2).mono (by omega))
    refine ⟨?_, ?_⟩
    · simp only [toom]
      refine BValid.append' (o' := o + 6 * 3 ^ k)
        (evalLayers_valid (ha.part _ 0) (ha.part _ 1) (ha.part _ 2)) ?_
        (by rw [length_evalLayers])
      refine BValid.append' (o' := o + 12 * 3 ^ k)
        (evalLayers_valid ((hb.part _ 0).mono (by omega)) ((hb.part _ 1).mono (by omega))
          ((hb.part _ 2).mono (by omega))) ?_ (by rw [length_evalLayers]; ring)
      refine BValid.append' (o' := o + 12 * 3 ^ k + toomLen k) b0 ?_ (by rw [length_toom])
      refine BValid.append' (o' := o + 12 * 3 ^ k + 2 * toomLen k) b1 ?_
        (by rw [length_toom]; ring)
      refine BValid.append' (o' := o + 12 * 3 ^ k + 3 * toomLen k) b2 ?_
        (by rw [length_toom]; ring)
      refine BValid.append' (o' := o + 12 * 3 ^ k + 4 * toomLen k) b3 ?_
        (by rw [length_toom]; ring)
      refine BValid.append' (o' := o + 12 * 3 ^ k + 5 * toomLen k) b4 ?_
        (by rw [length_toom]; ring)
      refine BValid.append' (o' := o + 12 * 3 ^ k + 5 * toomLen k + 12 * (2 * 3 ^ k))
        (interpLayers_valid (w0.mono (by omega)) (w1.mono (by omega)) (w2.mono (by omega))
          (w3.mono (by omega)) (w4.mono (by omega))) ?_ (by rw [length_interpLayers])
      exact recombLayers_valid (w0.mono (by omega)) ((vvalid_outV _ _).mono (by omega))
        ((vvalid_outV _ _).mono (by omega)) ((vvalid_outV _ _).mono (by omega))
        (w4.mono (by omega))
    · simp only [toom, toomLen]
      exact (vvalid_outV _ _).mono (by omega)

theorem toom_identity {S : Type*} [CommRing S] (p0 p1 p2 q0 q1 q2 : S[X]) (t : ℕ) :
    p0 * q0 + (p0 * q1 + p1 * q0) * X ^ t + (p0 * q2 + p1 * q1 + p2 * q0) * X ^ (2 * t) +
        (p1 * q2 + p2 * q1) * X ^ (3 * t) + p2 * q2 * X ^ (4 * t) =
      (p0 + p1 * X ^ t + p2 * X ^ (2 * t)) * (q0 + q1 * X ^ t + q2 * X ^ (2 * t)) := by
  ring

/-- **Toom-3.** If `a`, `b` represent `A`, `B` with length `3^k`, the output of `toom` represents
`A B` with length `2 · 3^k`. -/
theorem toom_spec {u2 u3 : R} (h2 : 2 * u2 = 1) (h3 : 3 * u3 = 1) {G : List (AGate R κ)}
    (hG : WFg G) : ∀ (k o : ℕ) (a b : ℕ → ASrc R κ) (Pa Pb : (MvPolynomial κ R)[X]),
    Placed G o (toom u2 u3 k o a b).1 → VRep (evalAGatesR [] G) (3 ^ k) a Pa →
    VRep (evalAGatesR [] G) (3 ^ k) b Pb →
    VRep (evalAGatesR [] G) (2 * 3 ^ k) (toom u2 u3 k o a b).2 (Pa * Pb)
  | 0, o, a, b, Pa, Pb, hpl, ha, hb => by
    simp only [toom] at hpl ⊢
    rw [pow_zero] at ha hb
    refine (vrep_outV hG hpl (P := Pa * Pb) (fun i hi => ?_) (fun i hi => ?_)).mono (by norm_num)
    · obtain rfl : i = 0 := by omega
      simp [agatePolyR, ha.2 0, hb.2 0, Polynomial.mul_coeff_zero]
    · rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rcases Nat.eq_zero_or_pos x.1 with h | h
      · rw [hb.coeff_eq_zero (show 1 ≤ x.2 by omega), mul_zero]
      · rw [ha.coeff_eq_zero (show 1 ≤ x.1 by omega), zero_mul]
  | k + 1, o, a, b, Pa, Pb, hpl, ha, hb => by
    have ih := toom_spec h2 h3 hG k
    simp only [toom] at hpl ⊢
    rw [pow_succ'] at ha hb
    obtain ⟨p0, p1, p2, ha0, ha1, ha2, rfl⟩ : ∃ p0 p1 p2 : (MvPolynomial κ R)[X],
        VRep (evalAGatesR [] G) (3 ^ k) (part (3 ^ k) 0 a) p0 ∧
        VRep (evalAGatesR [] G) (3 ^ k) (part (3 ^ k) 1 a) p1 ∧
        VRep (evalAGatesR [] G) (3 ^ k) (part (3 ^ k) 2 a) p2 ∧
        Pa = p0 + p1 * X ^ (3 ^ k) + p2 * X ^ (2 * 3 ^ k) :=
      ⟨_, _, _, ha.part _ 0, ha.part _ 1, ha.part _ 2,
        polyPart_decomp _ Pa fun i hi => ha.coeff_eq_zero hi⟩
    obtain ⟨q0, q1, q2, hb0, hb1, hb2, rfl⟩ : ∃ q0 q1 q2 : (MvPolynomial κ R)[X],
        VRep (evalAGatesR [] G) (3 ^ k) (part (3 ^ k) 0 b) q0 ∧
        VRep (evalAGatesR [] G) (3 ^ k) (part (3 ^ k) 1 b) q1 ∧
        VRep (evalAGatesR [] G) (3 ^ k) (part (3 ^ k) 2 b) q2 ∧
        Pb = q0 + q1 * X ^ (3 ^ k) + q2 * X ^ (2 * 3 ^ k) :=
      ⟨_, _, _, hb.part _ 0, hb.part _ 1, hb.part _ 2,
        polyPart_decomp _ Pb fun i hi => hb.coeff_eq_zero hi⟩
    have r1 := hpl.right' (o' := o + 6 * 3 ^ k) (by rw [length_evalLayers])
    have r2 := r1.right' (o' := o + 12 * 3 ^ k) (by rw [length_evalLayers]; ring)
    have r3 := r2.right' (o' := o + 12 * 3 ^ k + toomLen k) (by rw [length_toom])
    have r4 := r3.right' (o' := o + 12 * 3 ^ k + 2 * toomLen k) (by rw [length_toom]; ring)
    have r5 := r4.right' (o' := o + 12 * 3 ^ k + 3 * toomLen k) (by rw [length_toom]; ring)
    have r6 := r5.right' (o' := o + 12 * 3 ^ k + 4 * toomLen k) (by rw [length_toom]; ring)
    have r7 := r6.right' (o' := o + 12 * 3 ^ k + 5 * toomLen k) (by rw [length_toom]; ring)
    have r8 := r7.right' (o' := o + 12 * 3 ^ k + 5 * toomLen k + 12 * (2 * 3 ^ k))
      (by rw [length_interpLayers])
    obtain ⟨e1a, e2a, e5a⟩ := evalLayers_spec hG hpl.left ha0 ha1 ha2
    obtain ⟨e1b, e2b, e5b⟩ := evalLayers_spec hG r1.left hb0 hb1 hb2
    have v0 := ih _ _ _ _ _ r2.left ha0 hb0
    have v1 := ih _ _ _ _ _ r3.left e1a e1b
    have vm1 := ih _ _ _ _ _ r4.left e2a e2b
    have vm2 := ih _ _ _ _ _ r5.left e5a e5b
    have vinf := ih _ _ _ _ _ r6.left ha2 hb2
    obtain ⟨i1, i2, i3⟩ := interpLayers_spec h2 h3 hG r7.left (r0 := p0 * q0)
      (r1 := p0 * q1 + p1 * q0) (r2 := p0 * q2 + p1 * q1 + p2 * q0) (r3 := p1 * q2 + p2 * q1)
      (r4 := p2 * q2) v0 (v1.congr (by ring)) (vm1.congr (by ring)) (vm2.congr (by ring)) vinf
    have res := recombLayers_spec hG r8 v0 i1 i2 i3 vinf
    refine (res.congr (toom_identity _ _ _ _ _ _ _)).mono ?_
    rw [pow_succ]
    omega

end SCOps

end EpRigidity
