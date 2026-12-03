import EpRigidity.Proofs.V4.RandDich4

/-!
# Theorem 7.44: one size, all sizes, and the pointwise bound

* `dich_term`: one admissible size contributes at most `4·2^{−k}` (`k ≥ 72`).
* `badS_final`: `Pr[badS] ≤ 4(N+1)2^{−k}`.
-/

open Finset MeasureTheory Real

namespace EpRigidity

namespace RandDich

open RandBasic RandPi RandPerm RandDisint RandTyp RandMeas RandMa2 RandCfg RandGrid Classical

variable {k N : ℕ}

theorem two_rpow_mul_exp_le {m : ℝ} (hm : m ≤ 2 * k) :
    (2 : ℝ) ^ m * Real.exp (-(8 * k)) ≤ (2 : ℝ) ^ (-(k : ℝ)) := by
  rw [Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos two_pos, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hl := Real.log_two_lt_d9
  have hl0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

theorem dich_term {α C₁ : ℝ} (hα : 0 < α) (hC₁ : 1 ≤ C₁) (hk : 72 ≤ k)
    (hN : (N : ℝ) ≤ (k : ℝ) ^ C₁) (x : BVec k)
    (hn1 : (k : ℝ) / 3 ≤ (colSet x).card) (hn2 : ((colSet x).card : ℝ) ≤ 2 * k / 3)
    (hn'1 : (k : ℝ) / 3 ≤ (rowSet x).card) (hn'2 : ((rowSet x).card : ℝ) ≤ 2 * k / 3)
    {a : ℕ} (ha : a ∈ okSet α C₁ k N) :
    (2 : ℝ) ^ k * (((N.choose a * (2 * (gridΓ α C₁ k).card) ^ a : ℕ) : ℝ) *
      bnd12 α C₁ k N x a) ≤ 4 * (2 : ℝ) ^ (-(k : ℝ)) := by
  set n := (colSet x).card
  set n' := (rowSet x).card
  have hk' : (72 : ℝ) ≤ k := by exact_mod_cast hk
  have hsum : (n : ℝ) + n' = k := by exact_mod_cast card_col_add_row x
  have hn2' : 2 ≤ n := by
    have : (2 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hn'2' : 2 ≤ n' := by
    have : (2 : ℝ) ≤ n' := by linarith
    exact_mod_cast this
  have hnk : n ≤ k := by have := card_col_add_row x; omega
  have hn'k : n' ≤ k := by have := card_col_add_row x; omega
  have hk2 : 2 ≤ k := by omega
  set c : ℝ := ((N.choose a * (2 * (gridΓ α C₁ k).card) ^ a : ℕ) : ℝ)
  set L := Real.log (2 * N * (gridΓ α C₁ k).card)
  set E8 := Real.exp (-(8 * k))
  set F := Real.exp (-(8 * a * L))
  obtain ⟨hc1, hc2⟩ := count_bounds hα hC₁ hk2 hN ha
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hb1 := orient_term (N := N) (α := α) hC₁ (a := a) hk2 hn2' hnk (by omega : 1 ≤ n')
  have hb2 := orient_term (N := N) (α := α) hC₁ (a := a) hk2 hn'2' hn'k (by omega : 1 ≤ n)
  have hbnd : bnd12 α C₁ k N x a ≤
      2 ^ n' * ((2 : ℝ) ^ ((n' : ℝ) - 0.4 * n * n') + E8 * F) +
        2 ^ n * ((2 : ℝ) ^ ((n : ℝ) - 0.4 * n' * n) + E8 * F) := add_le_add hb1 hb2
  -- `nn' ≥ 2k²/9`
  have hnn : 2 * (k : ℝ) ^ 2 / 9 ≤ n * n' := by
    have : (n : ℝ) * n' = n * (k - n) := by rw [← hsum]; ring
    rw [this]
    nlinarith
  have hE8 : 0 ≤ E8 := (Real.exp_pos _).le
  have hF : 0 ≤ F := (Real.exp_pos _).le
  have hcF : c * F ≤ 1 := hc2
  -- the two main pieces
  have hP1 : ∀ m : ℕ, (m : ℝ) ≤ k →
      (2 : ℝ) ^ k * (2 ^ m * (c * (2 : ℝ) ^ ((m : ℝ) - 0.4 * n * n'))) ≤ (2 : ℝ) ^ (-(k : ℝ)) := by
    intro m hm
    calc (2 : ℝ) ^ k * (2 ^ m * (c * (2 : ℝ) ^ ((m : ℝ) - 0.4 * n * n')))
        ≤ (2 : ℝ) ^ k * (2 ^ m * ((2 : ℝ) ^ ((k : ℝ) ^ 2 / 30) *
            (2 : ℝ) ^ ((m : ℝ) - 0.4 * n * n'))) := by
          gcongr
      _ = (2 : ℝ) ^ ((k : ℝ) + m + (k : ℝ) ^ 2 / 30 + (m - 0.4 * n * n')) := by
          rw [Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_add two_pos,
            Real.rpow_natCast, Real.rpow_natCast]
          ring
      _ ≤ (2 : ℝ) ^ (-(k : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          nlinarith
  have hP2 : ∀ m : ℕ, (m : ℝ) ≤ k → (2 : ℝ) ^ k * (2 ^ m * (E8 * (c * F))) ≤
      (2 : ℝ) ^ (-(k : ℝ)) := by
    intro m hm
    calc (2 : ℝ) ^ k * (2 ^ m * (E8 * (c * F))) ≤ (2 : ℝ) ^ k * (2 ^ m * (E8 * 1)) := by
          gcongr
      _ = (2 : ℝ) ^ ((k : ℝ) + m) * E8 := by
          rw [Real.rpow_add two_pos, Real.rpow_natCast, Real.rpow_natCast]; ring
      _ ≤ (2 : ℝ) ^ (-(k : ℝ)) := two_rpow_mul_exp_le (by linarith)
  have hmn : (n : ℝ) - 0.4 * n' * n = n - 0.4 * n * n' := by ring
  calc (2 : ℝ) ^ k * (c * bnd12 α C₁ k N x a)
      ≤ (2 : ℝ) ^ k * (c * (2 ^ n' * ((2 : ℝ) ^ ((n' : ℝ) - 0.4 * n * n') + E8 * F) +
          2 ^ n * ((2 : ℝ) ^ ((n : ℝ) - 0.4 * n' * n) + E8 * F))) := by
        gcongr
    _ = (2 : ℝ) ^ k * (2 ^ n' * (c * (2 : ℝ) ^ ((n' : ℝ) - 0.4 * n * n'))) +
          (2 : ℝ) ^ k * (2 ^ n' * (E8 * (c * F))) +
          ((2 : ℝ) ^ k * (2 ^ n * (c * (2 : ℝ) ^ ((n : ℝ) - 0.4 * n * n'))) +
          (2 : ℝ) ^ k * (2 ^ n * (E8 * (c * F)))) := by rw [hmn]; ring
    _ ≤ (2 : ℝ) ^ (-(k : ℝ)) + (2 : ℝ) ^ (-(k : ℝ)) +
          ((2 : ℝ) ^ (-(k : ℝ)) + (2 : ℝ) ^ (-(k : ℝ))) := by
        gcongr
        · exact hP1 n' (by exact_mod_cast hn'k)
        · exact hP2 n' (by exact_mod_cast hn'k)
        · exact hP1 n (by exact_mod_cast hnk)
        · exact hP2 n (by exact_mod_cast hnk)
    _ = 4 * (2 : ℝ) ^ (-(k : ℝ)) := by ring

theorem badS_final {α C₁ : ℝ} (hα : 0 < α) (hC₁ : 1 ≤ C₁) (hk : 96 ≤ k)
    (hN : (N : ℝ) ≤ (k : ℝ) ^ C₁) (x : BVec k)
    (hn1 : (k : ℝ) / 3 ≤ (colSet x).card) (hn2 : ((colSet x).card : ℝ) ≤ 2 * k / 3)
    (hn'1 : (k : ℝ) / 3 ≤ (rowSet x).card) (hn'2 : ((rowSet x).card : ℝ) ≤ 2 * k / 3) :
    (weightLaw (Fin N × Fin k)).real (badS α C₁ k N x) ≤ 4 * (N + 1) * (2 : ℝ) ^ (-(k : ℝ)) := by
  have hk' : (96 : ℝ) ≤ k := by exact_mod_cast hk
  have h32 : 32 ≤ (colSet x).card := by
    have : (32 : ℝ) ≤ (colSet x).card := by linarith
    exact_mod_cast this
  have h32' : 32 ≤ (rowSet x).card := by
    have : (32 : ℝ) ≤ (rowSet x).card := by linarith
    exact_mod_cast this
  refine (badS_le hα hC₁ x hn1 hn2 hn'1 hn'2 h32 h32').trans ?_
  rw [mul_sum]
  calc ∑ a ∈ okSet α C₁ k N, (2 : ℝ) ^ k *
        (((N.choose a * (2 * (gridΓ α C₁ k).card) ^ a : ℕ) : ℝ) * bnd12 α C₁ k N x a)
      ≤ ∑ _a ∈ okSet α C₁ k N, 4 * (2 : ℝ) ^ (-(k : ℝ)) :=
        sum_le_sum fun a ha => dich_term hα hC₁ (by omega) hN x hn1 hn2 hn'1 hn'2 ha
    _ = (okSet α C₁ k N).card * (4 * (2 : ℝ) ^ (-(k : ℝ))) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (N + 1) * (4 * (2 : ℝ) ^ (-(k : ℝ))) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have := card_filter_le (range (N + 1))
          (fun a => (a : ℝ) < c5 α C₁ * (k : ℝ) ^ 2 / Real.log k)
        rw [card_range] at this
        unfold okSet
        exact_mod_cast this
    _ = 4 * (N + 1) * (2 : ℝ) ^ (-(k : ℝ)) := by ring

end RandDich

end EpRigidity
