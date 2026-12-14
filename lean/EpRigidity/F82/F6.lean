import EpRigidity.Proofs.V3.UpperC4
import EpRigidity.Proofs.Identities

/-!
# [82, Lemma 6.1] from [82, Theorem 5.1]: `BB_F6_of_F7`

`BB_F6` ([82, Lemma 6.1], tensor powers of a shear) follows from `BB_F7_two` and `BB_F7_three`
([82, Theorem 5.1] for `ℓ = 2` and `ℓ = 3`). Over a field `K`:

* if `30` is a unit in `K`, Theorem 5.9(b) of the package (`upper_ring30`, the three-Hadamard
  word) applies;
* in characteristic two, Theorem 5.9(c) (`upper_char2`, the construction over `𝔽₄`) applies;
* in characteristic `p = 3` or `5`, no such word exists with coefficients in `𝔽_p`, but the
  general three-Hadamard identity of the package (`II_8_identity`, part (b)) holds over the field
  `L = GaloisField p 2` of `p²` elements, for `u = 1` and a suitable `v ∈ L`. With `BB_F7_two`
  over `L` this gives a circuit for `Z_n` over `L`; restriction of scalars (`hasBinCircuit_realify`)
  gives one over `𝔽_p`, which maps into `K`.

The constant is uniform over all fields.
-/

open Matrix

namespace EpRigidity
namespace F82

/-- In a finite field with at least six elements there is `v` with `v ≠ 0`, `1 + v ≠ 0`,
`1 - v ≠ 0` and `1 + v² ≠ 0`. -/
theorem exists_good_v (L : Type) [Field L] [Fintype L] (h6 : 6 ≤ Fintype.card L) :
    ∃ v : L, v ≠ 0 ∧ (1 : L) + v ≠ 0 ∧ (1 : L) - v ≠ 0 ∧ (1 : L) ^ 2 + v ^ 2 ≠ 0 := by
  classical
  set P : Polynomial L := Polynomial.X ^ 2 + Polynomial.C 1 with hP
  have hP0 : P ≠ 0 := Polynomial.X_pow_add_C_ne_zero (by norm_num) 1
  set bad : Finset L := {0, -1, 1} ∪ P.roots.toFinset with hbad_def
  have hbad : bad.card ≤ 5 := by
    have h1 : ({0, -1, 1} : Finset L).card ≤ 3 := Finset.card_le_three
    have h2 : P.roots.toFinset.card ≤ 2 := by
      calc P.roots.toFinset.card ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ = 2 := Polynomial.natDegree_X_pow_add_C
    calc bad.card ≤ ({0, -1, 1} : Finset L).card + P.roots.toFinset.card :=
          Finset.card_union_le _ _
      _ ≤ 3 + 2 := Nat.add_le_add h1 h2
      _ = 5 := rfl
  obtain ⟨v, -, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := bad)
    (t := Finset.univ) (by rw [Finset.card_univ]; omega)
  simp only [hbad_def, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Multiset.mem_toFinset, not_or] at hv
  obtain ⟨⟨h0, hm1, h1⟩, hr⟩ := hv
  refine ⟨v, h0, ?_, ?_, ?_⟩
  · intro h
    apply hm1
    linear_combination h
  · intro h
    apply h1
    linear_combination -h
  · intro h
    apply hr
    rw [Polynomial.mem_roots hP0, Polynomial.IsRoot.def, hP]
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    linear_combination h

/-- **`Z_nᵀ` over `𝔽_p` for an odd prime `p`**, from `BB_F7_two`-type circuits for `H_n` over every
commutative ring in which `2` is a unit, through `GaloisField p 2`. -/
theorem zetaT_zmod (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) {n sH : ℕ}
    (hH : ∀ (R : Type) [CommRing R], IsUnit (2 : R) → HasBinCircuit R (hadamardMat R n) sH) :
    HasBinCircuit (ZMod p) (zetaMat (ZMod p) n)ᵀ
      (2 ^ n * (2 * 2) + (sH + sH + sH) * (2 * (2 * 2))) := by
  classical
  -- the field of `p²` elements
  let L := GaloisField p 2
  letI : Fintype L := Fintype.ofFinite L
  have hcard : Fintype.card L = p ^ 2 := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card p 2 (by norm_num)
  have h2L : (2 : L) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff L p 2).mp (by exact_mod_cast h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hdvd)
  have h6 : 6 ≤ Fintype.card L := by
    rw [hcard]
    have : 3 ≤ p := by
      have := hp.out.two_le
      omega
    nlinarith
  obtain ⟨v, hv0, hv1, hv2, hv3⟩ := exists_good_v L h6
  -- the three-Hadamard word over `L`, with `u = 1`
  have hword := II_8_identity_holds.2.1 L 1 v h2L one_ne_zero hv0 hv1 hv2 hv3
  have hHL := hH L (isUnit_iff_ne_zero.mpr h2L)
  have hZ : HasBinCircuit L (zetaMat L n) (sH + sH + sH) := by
    have hk : zetaMat L n =
        kronPow (Matrix.diagonal ![1 / (2 * 1 * v), 1 / (1 ^ 2 + v ^ 2)]) n * hadamardMat L n *
          kronPow (Matrix.diagonal ![(1 + v) / 2, (1 - v) / 2]) n * hadamardMat L n *
          kronPow (Matrix.diagonal ![v, 1]) n * hadamardMat L n *
          kronPow (Matrix.diagonal ![1, (1 ^ 2 + v ^ 2) / (v ^ 2 - 1 ^ 2)]) n := by
      rw [zetaMat, hword, hadamardMat]
      simp only [kronPow_mul]
    rw [hk]
    have h := ((((((kronPow_diag_sel ![1 / (2 * 1 * v), 1 / (1 ^ 2 + v ^ 2)] n).mul hHL).mul
      (kronPow_diag_sel ![(1 + v) / 2, (1 - v) / 2] n)).mul hHL).mul
      (kronPow_diag_sel ![v, 1] n)).mul hHL).mul
        (kronPow_diag_sel ![1, (1 ^ 2 + v ^ 2) / (v ^ 2 - 1 ^ 2)] n)
    simpa using h
  -- restriction of scalars to `𝔽_p`
  have hfr : Module.finrank (ZMod p) L = 2 := GaloisField.finrank p (by norm_num)
  let b : Module.Basis (Fin 2) (ZMod p) L := Module.finBasisOfFinrankEq (ZMod p) L hfr
  have hR := hasBinCircuit_realify b hZ.zetaT
  have h2 := hR.submatrix_inj (fun x : BVec n => (x, (0 : Fin 2)))
    (fun x : BVec n => (x, (0 : Fin 2))) (fun x y hxy => (Prod.mk.inj hxy).1)
  rw [card_BVec] at h2
  convert h2 using 1
  ext x y
  simp only [Matrix.submatrix_apply, realify_apply]
  rw [← F4.zetaT_map (algebraMap (ZMod p) L) n, Matrix.map_apply,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, b.repr_self]
  simp

/-- `Z_n` over a field of characteristic `p` (an odd prime), from circuits over `𝔽_p`. -/
theorem zeta_charP (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (K : Type) [Field K] [CharP K p]
    {n sH : ℕ}
    (hH : ∀ (R : Type) [CommRing R], IsUnit (2 : R) → HasBinCircuit R (hadamardMat R n) sH) :
    HasBinCircuit K (zetaMat K n) (2 ^ n * (2 * 2) + (sH + sH + sH) * (2 * (2 * 2))) := by
  have h := (zetaT_zmod p hp2 hH).map (ZMod.castHom (dvd_refl p) K)
  rw [F4.zetaT_map] at h
  exact h.zetaOfT

/-- The characteristic of a field is `2`, `3` or `5`, or `30` is a unit. -/
theorem ringChar_cases (K : Type) [Field K] :
    ringChar K = 2 ∨ ringChar K = 3 ∨ ringChar K = 5 ∨ IsUnit (30 : K) := by
  by_cases h : (30 : K) = 0
  · have hdvd : ringChar K ∣ 30 := ringChar.dvd (by exact_mod_cast h)
    rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | hp
    · have h235 : ringChar K ∣ 2 * (3 * 5) := by simpa using hdvd
      rcases (Nat.Prime.dvd_mul hp).mp h235 with h2 | h35
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
      · rcases (Nat.Prime.dvd_mul hp).mp h35 with h3 | h5
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3))
        · exact Or.inr (Or.inr (Or.inl
            ((Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5)).mp h5)))
    · rw [hp] at hdvd
      norm_num at hdvd
  · exact Or.inr (Or.inr (Or.inr (isUnit_iff_ne_zero.mpr h)))

/-- **`BB_F6` from `BB_F7_two` and `BB_F7_three`.** -/
theorem BB_F6_of_F7 (h2 : BB_F7_two) (h3 : BB_F7_three) : BB_F6 := by
  intro β hβ
  set β' := min β 1 with hβ'def
  have hβ' : 1 / 2 < β' := lt_min hβ (by norm_num)
  have hβ'1 : β' ≤ 1 := min_le_right _ _
  have hβ'β : β' ≤ β := min_le_left _ _
  obtain ⟨Ca, hCa⟩ := upper_ring30 h2 β' hβ'
  obtain ⟨Cc, _, hCc⟩ := upper_char2 h3 hβ' hβ'1
  obtain ⟨CH, hCH⟩ := h2 β' hβ'
  set C := max (max Ca Cc) (12 + 24 * CH) with hC
  refine ⟨max C 0, fun K _ j => ?_⟩
  have hX : (0 : ℝ) ≤ 2 ^ j * (1 + j : ℝ) ^ β' := by positivity
  have hmono : (1 + j : ℝ) ^ β' ≤ (1 + j : ℝ) ^ β :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) hβ'β
  -- it suffices to find a circuit within `C 2^j (1+j)^{β'}`
  suffices hs : ∃ s : ℕ, (s : ℝ) ≤ C * (2 ^ j * (1 + j : ℝ) ^ β') ∧
      HasBinCircuit K (zetaMat K j) s by
    obtain ⟨s, hs, hZ⟩ := hs
    refine ⟨s, ?_, hZ⟩
    calc (s : ℝ) ≤ C * (2 ^ j * (1 + j : ℝ) ^ β') := hs
      _ ≤ max C 0 * (2 ^ j * (1 + j : ℝ) ^ β') :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hX
      _ ≤ max C 0 * (2 ^ j * (1 + j : ℝ) ^ β) := by
          apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
          exact mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = max C 0 * 2 ^ j * (1 + j : ℝ) ^ β := by ring
  rcases ringChar_cases K with hch | hch | hch | h30
  · -- characteristic two
    haveI : CharP K 2 := ringChar.of_eq hch
    obtain ⟨s, hs, hZ, -⟩ := hCc K j
    refine ⟨s, ?_, hZ⟩
    calc (s : ℝ) ≤ Cc * 2 ^ j * (1 + j : ℝ) ^ β' := hs
      _ = Cc * (2 ^ j * (1 + j : ℝ) ^ β') := by ring
      _ ≤ C * (2 ^ j * (1 + j : ℝ) ^ β') :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hX
  · -- characteristic three
    haveI : CharP K 3 := ringChar.of_eq hch
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨sH, hsH, hH⟩ := hCH j
    refine ⟨_, ?_, zeta_charP 3 (by norm_num) K hH⟩
    have h1 : (1 : ℝ) ≤ (1 + j : ℝ) ^ β' :=
      Real.one_le_rpow (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) (by linarith)
    have h2j : (0 : ℝ) ≤ 2 ^ j := by positivity
    have hCge : 12 + 24 * CH ≤ C := le_max_right _ _
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hCge hX, mul_le_mul_of_nonneg_left h1 h2j]
  · -- characteristic five
    haveI : CharP K 5 := ringChar.of_eq hch
    haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    obtain ⟨sH, hsH, hH⟩ := hCH j
    refine ⟨_, ?_, zeta_charP 5 (by norm_num) K hH⟩
    have h1 : (1 : ℝ) ≤ (1 + j : ℝ) ^ β' :=
      Real.one_le_rpow (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) (by linarith)
    have h2j : (0 : ℝ) ≤ 2 ^ j := by positivity
    have hCge : 12 + 24 * CH ≤ C := le_max_right _ _
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hCge hX, mul_le_mul_of_nonneg_left h1 h2j]
  · -- `30` is a unit
    obtain ⟨s, hs, hZ, -⟩ := hCa K h30 j
    refine ⟨s, ?_, hZ⟩
    calc (s : ℝ) ≤ Ca * 2 ^ j * (1 + j : ℝ) ^ β' := hs
      _ = Ca * (2 ^ j * (1 + j : ℝ) ^ β') := by ring
      _ ≤ C * (2 ^ j * (1 + j : ℝ) ^ β') :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hX

end F82
end EpRigidity
