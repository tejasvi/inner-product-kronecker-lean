import EpRigidity.Proofs.V3.UpperC3
import EpRigidity.Proofs.V3.UpperAB
import EpRigidity.Statements.V3

/-!
# Theorem 5.9(c), part 4: the induction, and the theorem

* `sum_rpow_card_le`: `∑_{S ⊆ [j]} (1+|S|)^β ≤ 2^j (1+j/2)^β` for `0 ≤ β ≤ 1` (concavity, pairing
  `S` with its complement);
* `cZ_bound`: from F Thm 5.1 for `ℓ = 3`, `cZ k ≤ 2^k (C (1+k)^β + 1)` for `1/2 < β ≤ 1`, by strong
  induction: the sector recursion for even `k ≥ k₀`, Yates for even `k < k₀`, one Yates step for
  odd `k`;
* transfer `𝔽₄ → 𝔽₂` (realification, restricted to the coordinate `1`) and `𝔽₂ → R` for every
  commutative ring of characteristic two; `Z_k^{-1} = Z_k` there;
* `V3_upper_holds`: cases (a), (b), (c) together.
-/

open Matrix

namespace EpRigidity

namespace F4

/-- **Binomial Jensen**: `∑_{S ⊆ [j]} (1+|S|)^β ≤ 2^j (1+j/2)^β` for `0 ≤ β ≤ 1`. -/
theorem sum_rpow_card_le (j : ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    ∑ S : Finset (Fin j), (1 + (S.card : ℝ)) ^ β ≤ 2 ^ j * (1 + j / 2) ^ β := by
  have hcardN : ∀ S : Finset (Fin j), S.card ≤ j := fun S =>
    (Finset.card_le_univ S).trans_eq (Fintype.card_fin j)
  have hcard : ∀ S : Finset (Fin j), (S.card : ℝ) ≤ j := fun S => by exact_mod_cast hcardN S
  have hswap : ∑ S : Finset (Fin j), (1 + (S.card : ℝ)) ^ β =
      ∑ S : Finset (Fin j), (1 + ((j : ℝ) - S.card)) ^ β := by
    refine Fintype.sum_bijective (fun S : Finset (Fin j) => Sᶜ) compl_involutive.bijective _ _
      fun S => ?_
    rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub (hcardN S)]
    ring_nf
  have hmid : ∀ S : Finset (Fin j),
      (1 + (S.card : ℝ)) ^ β + (1 + ((j : ℝ) - S.card)) ^ β ≤ 2 * (1 + j / 2) ^ β := by
    intro S
    have hS := hcard S
    have hx : (1 + (S.card : ℝ)) ∈ Set.Ici (0 : ℝ) := by
      simp only [Set.mem_Ici]; positivity
    have hy : (1 + ((j : ℝ) - S.card)) ∈ Set.Ici (0 : ℝ) := by
      simp only [Set.mem_Ici]; linarith
    have h := (Real.concaveOn_rpow hβ0 hβ1).2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_eq_mul] at h
    have he : (1 / 2 : ℝ) * (1 + S.card) + 1 / 2 * (1 + (j - S.card)) = 1 + j / 2 := by ring
    rw [he] at h
    linarith
  have hsum := Finset.sum_le_sum fun S (_ : S ∈ (Finset.univ : Finset (Finset (Fin j)))) =>
    hmid S
  rw [Finset.sum_add_distrib, ← hswap, Finset.sum_const, Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  push_cast at hsum
  linarith

theorem sum_three_pow (j : ℕ) :
    ∑ S : Finset (Fin j), (3 : ℝ) ^ S.card = 2 ^ j * 2 ^ j := by
  have h := Finset.sum_pow_mul_eq_add_pow (3 : ℝ) 1 (Finset.univ : Finset (Fin j))
  simp only [one_pow, mul_one, Finset.card_univ, Fintype.card_fin, Finset.powerset_univ] at h
  rw [h, ← mul_pow]
  norm_num

/-- **The size bound over `𝔽₄`**, from F Thm 5.1 for `ℓ = 3`. -/
theorem cZ_bound (hF7 : BB_F7_three) {β : ℝ} (hβ : 1 / 2 < β) (hβ1 : β ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, (cZ k : ℝ) ≤ 2 ^ k * (C * (1 + k) ^ β + 1) := by
  obtain ⟨C₃, hC₃⟩ := hF7 β hβ
  choose sD hsD hcirc using hC₃
  have h3 : IsUnit (3 : Fq4) := by rw [three_eq_one]; exact isUnit_one
  have hD : ∀ r, HasBinCircuit Fq4 (fourierZ3 Fq4 ω r) (sD r) := fun r =>
    hcirc r Fq4 ω h3 ω_rel
  have hD2 : ∀ r, HasBinCircuit Fq4 (fourierZ3 Fq4 (ω ^ 2) r) (sD r) := fun r =>
    hcirc r Fq4 (ω ^ 2) h3 ω2_rel
  have hβ0 : 0 < β := by linarith
  set C₁ : ℝ := max C₃ 0 with hC₁
  have hC₁0 : 0 ≤ C₁ := le_max_right _ _
  have hsD' : ∀ r : ℕ, (sD r : ℝ) ≤ C₁ * 3 ^ r * (1 + r) ^ β := fun r =>
    (hsD r).trans (by gcongr; exact le_max_left _ _)
  -- the contraction constants
  set θ₀ : ℝ := 2 * (1 / 4 : ℝ) ^ β with hθ₀
  have hθ₀pos : 0 < θ₀ := by positivity
  have hθ₀1 : θ₀ < 1 := by
    have h1 : (1 / 4 : ℝ) ^ β < (1 / 4 : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hβ
    have h4 : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hθ₀]
    linarith
  set δ : ℝ := (1 - θ₀) / (2 * θ₀) with hδ
  have hδpos : 0 < δ := div_pos (by linarith) (by positivity)
  set θ : ℝ := (1 + θ₀) / 2 with hθ
  have hθ1 : θ < 1 := by rw [hθ]; linarith
  have hθδ : θ₀ * (1 + δ) = θ := by
    rw [hδ, hθ]
    field_simp
    ring
  set k₀ : ℕ := ⌈3 / δ⌉₊ with hk₀
  set C : ℝ := max ((2 + 2 * C₁) / (1 - θ)) k₀ with hC
  have hC0 : 0 ≤ C := le_trans (Nat.cast_nonneg _) (le_max_right _ _)
  have hCθ : 2 + 2 * C₁ ≤ C * (1 - θ) := by
    have := le_max_left ((2 + 2 * C₁) / (1 - θ)) (k₀ : ℝ)
    rwa [div_le_iff₀ (by linarith)] at this
  have hCk₀ : (k₀ : ℝ) ≤ C := le_max_right _ _
  -- the contraction inequality
  have hcontr : ∀ j : ℕ, k₀ ≤ j * 2 →
      2 * (1 + (j : ℝ) / 2) ^ β ≤ θ * (1 + ((j * 2 : ℕ) : ℝ)) ^ β := by
    intro j hj
    have hj' : 3 / δ ≤ ((j * 2 : ℕ) : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hj)
    have h3' : 3 ≤ δ * ((j * 2 : ℕ) : ℝ) := by
      rwa [div_le_iff₀ hδpos, mul_comm] at hj'
    have hx : (1 + (j : ℝ) / 2) = (1 / 4) * (4 + ((j * 2 : ℕ) : ℝ)) := by push_cast; ring
    rw [hx, Real.mul_rpow (by norm_num) (by positivity)]
    have hle : (4 + ((j * 2 : ℕ) : ℝ)) ≤ (1 + δ) * (1 + ((j * 2 : ℕ) : ℝ)) := by nlinarith
    have h1 : (4 + ((j * 2 : ℕ) : ℝ)) ^ β ≤ (1 + δ) * (1 + ((j * 2 : ℕ) : ℝ)) ^ β := by
      calc (4 + ((j * 2 : ℕ) : ℝ)) ^ β ≤ ((1 + δ) * (1 + ((j * 2 : ℕ) : ℝ))) ^ β :=
            Real.rpow_le_rpow (by positivity) hle hβ0.le
        _ = (1 + δ) ^ β * (1 + ((j * 2 : ℕ) : ℝ)) ^ β :=
            Real.mul_rpow (by positivity) (by positivity)
        _ ≤ (1 + δ) * (1 + ((j * 2 : ℕ) : ℝ)) ^ β := by
            gcongr
            calc (1 + δ) ^ β ≤ (1 + δ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) hβ1
              _ = 1 + δ := Real.rpow_one _
    calc 2 * ((1 / 4 : ℝ) ^ β * (4 + ((j * 2 : ℕ) : ℝ)) ^ β)
        = θ₀ * (4 + ((j * 2 : ℕ) : ℝ)) ^ β := by rw [hθ₀]; ring
      _ ≤ θ₀ * ((1 + δ) * (1 + ((j * 2 : ℕ) : ℝ)) ^ β) := by gcongr
      _ = θ * (1 + ((j * 2 : ℕ) : ℝ)) ^ β := by rw [← hθδ]; ring
  -- strong induction
  refine ⟨C, hC0, fun k => ?_⟩
  have key : ∀ k : ℕ, (cZ k : ℝ) ≤ 2 ^ k * (C * (1 + k) ^ β + 1) ∧
      (k % 2 = 0 → (cZ k : ℝ) ≤ 2 ^ k * (C * (1 + k) ^ β)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    have hpow1 : (1 : ℝ) ≤ (1 + k) ^ β :=
      Real.one_le_rpow (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) hβ0.le
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    suffices hev : k % 2 = 0 → (cZ k : ℝ) ≤ 2 ^ k * (C * (1 + k) ^ β) by
      by_cases hk : k % 2 = 0
      · exact ⟨(hev hk).trans (by nlinarith), hev⟩
      · refine ⟨?_, fun h => absurd h hk⟩
        -- odd `k`: one Yates step
        obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
        have hr := (ih r (by omega)).2 (by omega)
        have hstep : (cZ (r + 1) : ℝ) ≤ 2 ^ (r + 1) + 2 * cZ r := by exact_mod_cast cZ_succ r
        have hmono : (1 + (r : ℝ)) ^ β ≤ (1 + ((r + 1 : ℕ) : ℝ)) ^ β :=
          Real.rpow_le_rpow (by positivity) (by push_cast; linarith) hβ0.le
        have hCm := mul_le_mul_of_nonneg_left hmono hC0
        calc (cZ (r + 1) : ℝ) ≤ 2 ^ (r + 1) + 2 * cZ r := hstep
          _ ≤ 2 ^ (r + 1) + 2 * (2 ^ r * (C * (1 + r) ^ β)) := by gcongr
          _ = 2 ^ (r + 1) * (C * (1 + r) ^ β + 1) := by rw [pow_succ]; ring
          _ ≤ 2 ^ (r + 1) * (C * (1 + ((r + 1 : ℕ) : ℝ)) ^ β + 1) := by gcongr
    intro hk
    by_cases hsmall : k < k₀ ∨ k = 0
    · -- small even `k`: Yates
      have hy : (cZ k : ℝ) ≤ k * 2 ^ k := by exact_mod_cast cZ_yates k
      have hkC : (k : ℝ) ≤ C := by
        rcases hsmall with h | h
        · exact le_trans (by exact_mod_cast h.le) hCk₀
        · rw [h]; simpa using hC0
      calc (cZ k : ℝ) ≤ k * 2 ^ k := hy
        _ ≤ C * 2 ^ k := by gcongr
        _ ≤ 2 ^ k * (C * (1 + k) ^ β) := by
          nlinarith [mul_le_mul_of_nonneg_left hpow1 (mul_nonneg hC0 h2k.le)]
    · -- large even `k`: the sector recursion
      push Not at hsmall
      obtain ⟨hk₀k, hk0⟩ := hsmall
      obtain ⟨j, rfl⟩ : ∃ j, k = j * 2 := ⟨k / 2, by omega⟩
      have hrec : (cZ (j * 2) : ℝ) ≤ 2 * ∑ S : Finset (Fin j), (2 : ℝ) ^ (j - S.card) * cZ S.card +
          2 * ∑ S : Finset (Fin j), (sD S.card : ℝ) := by
        exact_mod_cast cZ_rec j sD hD hD2
      set X : ℝ := (1 + ((j * 2 : ℕ) : ℝ)) ^ β with hX
      set A : ℝ := (1 + (j : ℝ) / 2) ^ β with hA
      set P : ℝ := (2 : ℝ) ^ j with hP
      have hX1 : 1 ≤ X := hpow1
      have hP0 : 0 ≤ P := by positivity
      have hS1 : ∑ S : Finset (Fin j), (2 : ℝ) ^ (j - S.card) * cZ S.card ≤
          P * (C * (P * A) + P) := by
        calc ∑ S : Finset (Fin j), (2 : ℝ) ^ (j - S.card) * cZ S.card
            ≤ ∑ S : Finset (Fin j), P * (C * (1 + (S.card : ℝ)) ^ β + 1) := by
              refine Finset.sum_le_sum fun S _ => ?_
              have hSj : S.card ≤ j := (Finset.card_le_univ S).trans_eq (Fintype.card_fin j)
              have hih := (ih S.card (by omega)).1
              calc (2 : ℝ) ^ (j - S.card) * cZ S.card
                  ≤ 2 ^ (j - S.card) * (2 ^ S.card * (C * (1 + (S.card : ℝ)) ^ β + 1)) := by
                    gcongr
                _ = P * (C * (1 + (S.card : ℝ)) ^ β + 1) := by
                    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hSj]
          _ = P * (C * ∑ S : Finset (Fin j), (1 + (S.card : ℝ)) ^ β + P) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
                Finset.card_univ, Fintype.card_finset, Fintype.card_fin, hP]
              simp
          _ ≤ P * (C * (P * A) + P) := by
              gcongr
              exact sum_rpow_card_le j hβ0.le hβ1
      have hS2 : ∑ S : Finset (Fin j), (sD S.card : ℝ) ≤ C₁ * (P * P) * X := by
        calc ∑ S : Finset (Fin j), (sD S.card : ℝ)
            ≤ ∑ S : Finset (Fin j), C₁ * (3 : ℝ) ^ S.card * X := by
              refine Finset.sum_le_sum fun S _ => (hsD' _).trans ?_
              have hSj : (S.card : ℝ) ≤ ((j * 2 : ℕ) : ℝ) := by
                exact_mod_cast (Finset.card_le_univ S).trans
                  ((Fintype.card_fin j).trans_le (by omega))
              rw [hX]
              gcongr
          _ = C₁ * (P * P) * X := by
              rw [← Finset.sum_mul, ← Finset.mul_sum, sum_three_pow, hP]
      have hc := hcontr j hk₀k
      have e1 : 2 * C * A + 2 + 2 * C₁ * X ≤ C * X := by
        nlinarith [mul_le_mul_of_nonneg_left hc hC0,
          mul_le_mul_of_nonneg_left (show C * θ + 2 + 2 * C₁ ≤ C by linarith)
            (show (0 : ℝ) ≤ X by positivity)]
      calc (cZ (j * 2) : ℝ) ≤ 2 * (P * (C * (P * A) + P)) + 2 * (C₁ * (P * P) * X) := by
            linarith
        _ = P * P * (2 * C * A + 2 + 2 * C₁ * X) := by ring
        _ ≤ P * P * (C * X) := by gcongr
        _ = 2 ^ (j * 2) * (C * X) := by rw [hP, mul_two, pow_add]
  exact (key k).1

/-! ## Transfer to rings of characteristic two -/

theorem matZ1_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (matZ1 R).map f = matZ1 S := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matZ1]

theorem zetaT_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k : ℕ) :
    (zetaMat R k)ᵀ.map f = (zetaMat S k)ᵀ := by
  ext x y
  simp only [Matrix.map_apply, Matrix.transpose_apply, zetaMat, kronPow_apply, map_prod]
  exact Finset.prod_congr rfl fun i _ => congrFun (congrFun (matZ1_map f) (y i)) (x i)

/-- `𝔽₄ → 𝔽₂`: realify and keep the coordinate of `1`. -/
theorem zetaT_F2 {k s : ℕ} (h : HasBinCircuit Fq4 (zetaMat Fq4 k)ᵀ s) :
    HasBinCircuit (ZMod 2) (zetaMat (ZMod 2) k)ᵀ (2 ^ k * (2 * 2) + s * (2 * (2 * 2))) := by
  have hR := hasBinCircuit_realify basis h
  have h2 := hR.submatrix_inj (fun x : BVec k => (x, (0 : Fin 2)))
    (fun x : BVec k => (x, (0 : Fin 2))) (fun x y hxy => (Prod.mk.inj hxy).1)
  rw [card_BVec] at h2
  convert h2 using 1
  ext x y
  simp only [Matrix.submatrix_apply, realify_apply, basis_zero, mul_one]
  rw [← zetaT_map (algebraMap (ZMod 2) Fq4) k, Matrix.map_apply,
    Algebra.algebraMap_eq_smul_one, map_smul, repr_one]
  simp

/-- `𝔽₂ → R` for a commutative ring of characteristic two. -/
theorem zetaT_charTwo (R : Type*) [CommRing R] [CharP R 2] {k s : ℕ}
    (h : HasBinCircuit (ZMod 2) (zetaMat (ZMod 2) k)ᵀ s) : HasBinCircuit R (zetaMat R k)ᵀ s := by
  have := h.map (ZMod.castHom (dvd_refl 2) R)
  rwa [zetaT_map] at this

end F4

theorem matZ1_eq_flip {R : Type*} [CommRing R] :
    matZ1 R = selMat flip2 (fun _ => 1) * (matZ1 R)ᵀ * selMat flip2 (fun _ => 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [selMat, Matrix.mul_apply, Fin.sum_univ_two, flip2, matZ1]

/-- `C(Z_k) ≤ C(Z_kᵀ)` over a commutative ring. -/
theorem HasBinCircuit.zetaOfT {R : Type*} [CommRing R] {n s : ℕ}
    (h : HasBinCircuit R (zetaMat R n)ᵀ s) : HasBinCircuit R (zetaMat R n) s := by
  rw [zetaMat, kronPow_transpose, kronPow_def] at h
  rw [zetaMat, kronPow_def]
  exact hasBinCircuit_kronProd_factor (fun _ => matZ1 R) (fun _ => (matZ1 R)ᵀ)
    (fun _ => ⟨flip2, fun _ => 1, flip2, fun _ => 1, matZ1_eq_flip⟩) h

/-- In characteristic two, `μ_k = Z_k`. -/
theorem mobius_eq_zeta_charTwo (R : Type*) [CommRing R] [CharP R 2] (k : ℕ) :
    mobiusMat R k = zetaMat R k := by
  have : matMu1 R = matZ1 R := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matMu1, matZ1, CharTwo.neg_eq]
  rw [mobiusMat, zetaMat, this]

/-- **Theorem 5.9(c)**, for `1/2 < β ≤ 1`. -/
theorem upper_char2 (hF7 : BB_F7_three) {β : ℝ} (hβ : 1 / 2 < β) (hβ1 : β ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : Type) [CommRing R] [CharP R 2] (k : ℕ), ∃ s : ℕ,
      (s : ℝ) ≤ C * 2 ^ k * (1 + k : ℝ) ^ β ∧
      HasBinCircuit R (zetaMat R k) s ∧ HasBinCircuit R (mobiusMat R k) s ∧
      HasBinCircuit R (zetaMat R k)ᵀ s ∧ HasBinCircuit R (disjMat R k) s := by
  obtain ⟨C, hC0, hC⟩ := F4.cZ_bound hF7 hβ hβ1
  refine ⟨12 + 8 * C, by positivity, fun R _ _ k => ?_⟩
  have hT := F4.zetaT_charTwo R (F4.zetaT_F2 (F4.cZ_spec k))
  refine ⟨_, ?_, hT.zetaOfT, ?_, hT, hT.zetaOfT.disjOfZeta⟩
  · have hb := hC k
    have hpow1 : (1 : ℝ) ≤ (1 + k : ℝ) ^ β :=
      Real.one_le_rpow (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) (by linarith)
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hpow1 h2k.le,
      mul_le_mul_of_nonneg_left hpow1 (mul_nonneg h2k.le hC0)]
  · rw [mobius_eq_zeta_charTwo]
    exact hT.zetaOfT

/-- **Theorem 5.9 holds.** -/
theorem V3_upper_holds : V3_upper := by
  intro ε hε
  classical
  have hβ : (1 : ℝ) / 2 < 1 / 2 + ε := by linarith
  have hε' : 0 < min ε (1 / 4) := lt_min hε (by norm_num)
  have hβ' : (1 : ℝ) / 2 < 1 / 2 + min ε (1 / 4) := by linarith
  have hβ'1 : 1 / 2 + min ε (1 / 4) ≤ 1 := by linarith [min_le_right ε (1 / 4)]
  have hexp : 1 / 2 + min ε (1 / 4) ≤ 1 / 2 + ε := by linarith [min_le_left ε (1 / 4)]
  let Ca : ℝ := if h : BB_F6 then (upper_field h _ hβ).choose else 0
  let Cb : ℝ := if h : BB_F7_two then (upper_ring30 h _ hβ).choose else 0
  let Cc : ℝ := if h : BB_F7_three then (upper_char2 h hβ' hβ'1).choose else 0
  refine ⟨max Ca (max Cb Cc), ?_, ?_, ?_⟩
  · intro h K _ k
    obtain ⟨s, hs, rest⟩ := (upper_field h _ hβ).choose_spec K k
    refine ⟨s, hs.trans ?_, rest⟩
    have hle : (upper_field h _ hβ).choose ≤ max Ca (max Cb Cc) := by
      have : Ca = (upper_field h _ hβ).choose := dif_pos h
      rw [← this]
      exact le_max_left _ _
    gcongr
  · intro h R _ h30 k
    obtain ⟨s, hs, rest⟩ := (upper_ring30 h _ hβ).choose_spec R h30 k
    refine ⟨s, hs.trans ?_, rest⟩
    have hle : (upper_ring30 h _ hβ).choose ≤ max Ca (max Cb Cc) := by
      have : Cb = (upper_ring30 h _ hβ).choose := dif_pos h
      rw [← this]
      exact (le_max_left _ _).trans (le_max_right _ _)
    gcongr
  · intro h R _ _ k
    obtain ⟨hC0, hC⟩ := (upper_char2 h hβ' hβ'1).choose_spec
    obtain ⟨s, hs, rest⟩ := hC R k
    refine ⟨s, hs.trans ?_, rest⟩
    have hle : (upper_char2 h hβ' hβ'1).choose ≤ max Ca (max Cb Cc) := by
      have : Cc = (upper_char2 h hβ' hβ'1).choose := dif_pos h
      rw [← this]
      exact (le_max_right _ _).trans (le_max_right _ _)
    have hpow : (1 + k : ℝ) ^ (1 / 2 + min ε (1 / 4)) ≤ (1 + k : ℝ) ^ (1 / 2 + ε) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) hexp
    calc (upper_char2 h hβ' hβ'1).choose * 2 ^ k * (1 + k : ℝ) ^ (1 / 2 + min ε (1 / 4))
        ≤ (upper_char2 h hβ' hβ'1).choose * 2 ^ k * (1 + k : ℝ) ^ (1 / 2 + ε) := by gcongr
      _ ≤ max Ca (max Cb Cc) * 2 ^ k * (1 + k : ℝ) ^ (1 / 2 + ε) := by gcongr

end EpRigidity
